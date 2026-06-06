/-
Cholesky Factorization in Lean 4
Shant Zargarian — Math 157 Final Project

This file formalizes the existence of the Cholesky factorization for real
symmetric positive-definite matrices. Given a positive-definite matrix S,
we construct a lower-triangular matrix L such that S = L · Lᵀ.

Steps Required:

  1. Start from the LDL decomposition S = L₀ · D · L₀ᴴ  (Mathlib).
  2. Show that the diagonal entries of D are positive reals.
  3. Define D^{1/2} as the entrywise real square root of D.
  4. Verify that D^{1/2} · (D^{1/2})ᵀ = D.
  5. Define the Cholesky factor as L := L₀ · D^{1/2}.
  6. Compute L · Lᵀ = L₀ · D^{1/2} · (D^{1/2})ᵀ · L₀ᵀ = L₀ · D · L₀ᵀ = S.
  7. Show L is lower triangular (product of lower-triangular matrices).

For real matrices the conjugate transpose Mᴴ coincides with the ordinary
transpose Mᵀ, so the Hermitian formulation of LDL specializes to the
symmetric real case that we care about.
-/

import Mathlib.Analysis.Matrix.LDL
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
  [LinearOrder n] [WellFoundedLT n] [LocallyFiniteOrderBot n]

/-
  The two key objects are the diagonal sqrt matrix D^{1/2} and the
  Cholesky factor L = L₀ · D^{1/2}. Both are noncomputable because
  Mathlib's LDL decomposition relies on Gram-Schmidt, which is itself
  noncomputable.
-/

/-- The diagonal sqrt matrix D^{1/2}, whose (i,i)-entry is
    sqrt(LDL.diagEntries hS i). Off-diagonal entries are zero. -/
noncomputable def sqrtDiag {S : Matrix n n ℝ} (hS : S.PosDef) : Matrix n n ℝ :=
  diagonal (fun i => Real.sqrt (LDL.diagEntries hS i))

/-- The Cholesky factor L := L₀ · D^{1/2}, where L₀ comes from the LDL
    decomposition and D^{1/2} is the entrywise diagonal square root.
    The factorization identity `lower_conj_transpose` shows S = L · Lᵀ. -/
noncomputable def lower {S : Matrix n n ℝ} (hS : S.PosDef) : Matrix n n ℝ :=
  LDL.lower hS * sqrtDiag hS






-- STEP 1: THE LDL DECOMPOSITION (from Mathlib)

/-
  We re-state a few results from Mathlib.Analysis.Matrix.LDL as local
  lemmas so the dependency on the LDL file is documented in one place
  and later steps can reference them with shorter names. No proof work is required.
  They are just wrappers for Mathlib theorems that already exist.
-/

omit [DecidableEq n] in
/-- The LDL decomposition gives S = L₀ · D · L₀ᴴ. -/
lemma ldl_decomposition {S : Matrix n n ℝ} (hS : S.PosDef) :
    LDL.lower hS * LDL.diag hS * (LDL.lower hS)ᴴ = S :=
  LDL.lower_conj_diag hS

omit [DecidableEq n] in
/-- The inverse of the LDL lower factor is lower-triangular:
    entries with row index strictly less than column index are zero. -/
lemma ldl_lowerInv_triangular {S : Matrix n n ℝ} (hS : S.PosDef)
    {i j : n} (hij : i < j) :
    LDL.lowerInv hS i j = 0 :=
  LDL.lowerInv_triangular hS hij

omit [DecidableEq n] in
/-- D is a congruence of S via the inverse lower factor:
    D = L₀⁻¹ · S · (L₀⁻¹)ᴴ. This is key for proving D is positive-definite. -/
lemma ldl_diag_congruence {S : Matrix n n ℝ} (hS : S.PosDef) :
    LDL.diag hS = LDL.lowerInv hS * S * (LDL.lowerInv hS)ᴴ :=
  LDL.diag_eq_lowerInv_conj hS

/-- Definitional unfolding of sqrtDiag. -/
lemma sqrtDiag_eq_diagonal {S : Matrix n n ℝ} (hS : S.PosDef) :
    sqrtDiag hS = diagonal (fun i => Real.sqrt (LDL.diagEntries hS i)) := rfl

/-- Definitional unfolding of the Cholesky factor. -/
lemma lower_eq_mul {S : Matrix n n ℝ} (hS : S.PosDef) :
    lower hS = LDL.lower hS * sqrtDiag hS := rfl






-- STEP 2: POSITIVITY OF DIAGONAL ENTRIES


/-
  We need to show that each LDL.diagEntries hS i is
  a positive real number so Real.sqrt is well-behaved.

  Proof sketch: by ldl_diag_congruence, D = L₀⁻¹ · S · (L₀⁻¹)ᴴ. Since S
  is positive-definite and L₀⁻¹ is invertible (Mathlib gives an
  Invertible instance on LDL.lowerInv), D is also positive-definite.
  A positive-definite diagonal matrix has strictly positive diagonal entries
  because D_ii = eᵢᵀ · D · eᵢ > 0 for each standard basis vector eᵢ.
-/

omit [DecidableEq n] in
/-- The diagonal entries of D are positive reals. This follows because
    D = L₀⁻¹ · S · (L₀⁻¹)ᴴ is a congruence of the positive-definite matrix S
    by the invertible matrix L₀⁻¹, so D itself is positive-definite. The
    diagonal entries of any positive-definite matrix are positive. -/
lemma diagEntries_pos {S : Matrix n n ℝ} (hS : S.PosDef) (i : n) :
    0 < LDL.diagEntries hS i := by
  -- D is positive-definite: D = L₀⁻¹ · S · (L₀⁻¹)ᴴ is a congruence of S
  -- by an invertible matrix, which preserves positive-definiteness.
  have hD : (LDL.diag hS).PosDef := by
    rw [LDL.diag_eq_lowerInv_conj]
    exact hS.mul_mul_conjTranspose_same (vecMul_injective_of_invertible (LDL.lowerInv hS))
  -- The diagonal entries of any PosDef matrix are positive.
  have h : 0 < (LDL.diag hS) i i := hD.diag_pos
  -- Unfold LDL.diag = diagonal(diagEntries) and simplify diagonal d i i = d i.
  simp [LDL.diag] at h
  exact h







-- STEP 3: PROPERTIES OF THE DIAGONAL SQUARE ROOT

/-
  Since sqrtDiag is defined via Matrix.diagonal, off-diagonal entries
  are zero by construction and diagonal entries are the square roots of
  the LDL diagonal entries. These follow directly from the definition
  and the diagonal_apply lemmas in Mathlib.
-/

/-- The diagonal entries of D^{1/2} are the square roots of diagEntries. -/
@[simp]
lemma sqrtDiag_apply_eq {S : Matrix n n ℝ} (hS : S.PosDef) (i : n) :
    sqrtDiag hS i i = Real.sqrt (LDL.diagEntries hS i) := by
  simp [sqrtDiag]

/-- Off-diagonal entries of D^{1/2} are zero. -/
@[simp]
lemma sqrtDiag_apply_ne {S : Matrix n n ℝ} (hS : S.PosDef)
    {i j : n} (hij : i ≠ j) :
    sqrtDiag hS i j = 0 := by
  simp [sqrtDiag, hij]

/-- D^{1/2} is symmetric, since any diagonal matrix is symmetric. -/
lemma sqrtDiag_isSymm {S : Matrix n n ℝ} (hS : S.PosDef) :
    (sqrtDiag hS).IsSymm := by
  show (sqrtDiag hS)ᵀ = sqrtDiag hS
  ext i j
  simp only [transpose_apply, sqrtDiag, diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]






-- STEP 4: D^{1/2} · (D^{1/2})ᵀ = D

/-
  Since D^{1/2} is a diagonal matrix with entries √dᵢ, its transpose is
  itself (diagonal matrices are symmetric). So D^{1/2} · (D^{1/2})ᵀ =
  D^{1/2} · D^{1/2} = diagonal(sqrt(dᵢ) · sqrt(dᵢ)) = diagonal(dᵢ) = D, using
  Real.mul_self_sqrt (which requires 0 ≤ dᵢ from Step 2).
-/

/-- D^{1/2} squared (via transpose) gives back D. The key identity is
    sqrt(dᵢ) · sqrt(dᵢ) = dᵢ for each positive diagonal entry dᵢ. -/
lemma sqrtDiag_mul_transpose {S : Matrix n n ℝ} (hS : S.PosDef) :
    sqrtDiag hS * (sqrtDiag hS)ᵀ = LDL.diag hS := by
  -- Bridge the instances: rewrite LDL.diag as diagonal with section instances.
  have heq : LDL.diag hS = diagonal (LDL.diagEntries hS) := by
    ext a b; unfold LDL.diag
    by_cases h : a = b <;> simp [h]
  rw [heq]
  -- Now both sides use consistent instances. Simplify the product matrix.
  simp only [sqrtDiag, diagonal_transpose, diagonal_mul_diagonal,
    Real.mul_self_sqrt (le_of_lt (diagEntries_pos hS _))]





-- STEP 5 & 6: THE MAIN FACTORIZATION  S = L · Lᵀ

/-
  The main computation L · Lᵀ:

    L · Lᵀ = (L₀ · D^{1/2}) · (L₀ · D^{1/2})ᵀ
           = (L₀ · D^{1/2}) · ((D^{1/2})ᵀ · L₀ᵀ)
           = L₀ · (D^{1/2} · (D^{1/2})ᵀ) · L₀ᵀ     (by associativity)
           = L₀ · D · L₀ᵀ                            (by Step 4)
           = L₀ · D · L₀ᴴ                            (ᴴ = ᵀ for real matrices)
           = S                                         (by LDL decomposition)
-/

/-- The core Cholesky factorization identity: S = L · Lᵀ. -/
theorem lower_conj_transpose {S : Matrix n n ℝ} (hS : S.PosDef) :
    lower hS * (lower hS)ᵀ = S := by
  -- Unfold L = L₀ · D^{1/2}
  unfold lower
  -- (L₀ · D^{1/2})ᵀ = (D^{1/2})ᵀ · L₀ᵀ
  rw [transpose_mul]
  -- Reassociate: L₀ · (D^{1/2} · (D^{1/2})ᵀ) · L₀ᵀ
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (sqrtDiag hS)]
  -- D^{1/2} · (D^{1/2})ᵀ = D  (Step 4)
  rw [sqrtDiag_mul_transpose]
  -- Reassociate: (L₀ · D) · L₀ᵀ
  rw [← Matrix.mul_assoc]
  -- Convert L₀ᵀ to L₀ᴴ (trivial for ℝ) and apply LDL decomposition
  rw [← conjTranspose_eq_transpose_of_trivial (LDL.lower hS)]
  exact ldl_decomposition hS




-- STEP 7: LOWER TRIANGULARITY

/-
  The Cholesky factor L = L₀ · D^{1/2} is lower-triangular because it is
  the product of two lower-triangular matrices:

  • L₀ = (LDL.lowerInv)⁻¹ is lower-triangular. Mathlib shows LDL.lowerInv
    is lower-triangular (LDL.lowerInv_triangular), and the inverse of a
    lower-triangular invertible matrix is lower-triangular.
  • D^{1/2} = diagonal(...) is diagonal, hence lower-triangular.

  The product of two lower-triangular matrices is lower-triangular because
  for i < j, (A · B)_{ij} = Σ_k A_{ik} · B_{kj}. In each summand, either
  k ≤ i < j so B_{kj} = 0 (B is lower-triangular), or k > i so A_{ik} = 0
  (A is lower-triangular).
-/

omit [DecidableEq n] in
/-- The LDL lower factor L₀ = (LDL.lowerInv)⁻¹ is lower-triangular.
    This follows because LDL.lowerInv is lower-triangular and invertible,
    and the inverse of a lower-triangular invertible matrix is lower-triangular
    (by `blockTriangular_inv_of_blockTriangular`). -/
private lemma ldl_lower_triangular {S : Matrix n n ℝ} (hS : S.PosDef)
    {i j : n} (hij : i < j) :
    LDL.lower hS i j = 0 := by
  -- LDL.lowerInv is lower-triangular, i.e., BlockTriangular with reversed order
  have hBT : BlockTriangular (LDL.lowerInv hS) OrderDual.toDual :=
    fun _ _ h => LDL.lowerInv_triangular hS h
  -- The inverse of a block-triangular invertible matrix is block-triangular
  have hBT_inv := blockTriangular_inv_of_blockTriangular hBT
  -- LDL.lower = (LDL.lowerInv)⁻¹ by definition
  exact hBT_inv hij

/-- The Cholesky factor is lower-triangular: entries above the diagonal are zero. -/
theorem lower_triangular {S : Matrix n n ℝ} (hS : S.PosDef) :
    ∀ (i j : n), i < j → lower hS i j = 0 := by
  intro i j hij
  -- Unfold L = L₀ · D^{1/2} and expand the matrix product entry
  show (LDL.lower hS * sqrtDiag hS) i j = 0
  rw [mul_apply]
  -- Show every term in the sum ∑_k L₀(i,k) · D^{1/2}(k,j) is zero
  apply Finset.sum_eq_zero
  intro k _
  simp only [sqrtDiag, diagonal_apply]
  -- Case split on whether k = j (the only potentially nonzero diagonal entry)
  by_cases hk : k = j
  -- k = j: L₀(i,j) = 0 since L₀ is lower-triangular and i < j
  · simp [hk, ldl_lower_triangular hS hij]
  -- k ≠ j: D^{1/2}(k,j) = 0 since D^{1/2} is diagonal
  · simp [hk]




-- MAIN EXISTENCE THEOREM

/-
  We package everything into a single existence statement: for any real
  symmetric positive-definite matrix S, there exists a lower-triangular
  matrix L such that S = L · Lᵀ. This is the main theorem — it gives
  the existence of the Cholesky factorization.
-/
theorem cholesky_existence {S : Matrix n n ℝ} (hS : S.PosDef) :
    ∃ L : Matrix n n ℝ, L * Lᵀ = S ∧ (∀ i j, i < j → L i j = 0) :=
  ⟨lower hS, lower_conj_transpose hS, lower_triangular hS⟩
