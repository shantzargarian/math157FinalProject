# Cholesky Factorization in Lean 4

**Shant Zargarian — Math 157: Intro to Mathematical Software, Spring 2026**

## Overview

This project formalizes the existence of the **Cholesky factorization** for real symmetric positive-definite matrices in Lean 4, building on the Mathlib library. Given a positive-definite matrix $S$, we construct a lower-triangular matrix $L$ such that $S = L \cdot L^\top$.

## Main Result

```
theorem cholesky_existence {S : Matrix n n ℝ} (hS : S.PosDef) :
    ∃ L : Matrix n n ℝ, L * Lᵀ = S ∧ (∀ i j, i < j → L i j = 0)
```

For any real symmetric positive-definite matrix $S$, there exists a lower-triangular matrix $L$ such that $S = L \cdot L^\top$.

## Proof Strategy

The proof proceeds in seven steps, starting from the LDL decomposition available in Mathlib:

1. **LDL Decomposition**: Invoke Mathlib's LDL decomposition to write $S = L_0 \cdot D \cdot L_0^\top$.
2. **Positivity of Diagonal Entries**: Show the diagonal entries of $D$ are positive reals, since $D$ is a congruence of the positive-definite matrix $S$ by an invertible matrix.
3. **Diagonal Square Root**: Define $D^{1/2}$ as the entrywise real square root of $D$.
4. **Square Root Identity**: Verify $D^{1/2} \cdot (D^{1/2})^\top = D$.
5. **Cholesky Factor**: Define the Cholesky factor as $L := L_0 \cdot D^{1/2}$.
6. **Factorization**: Compute $L \cdot L^\top = L_0 \cdot D \cdot L_0^\top = S$.
7. **Lower Triangularity**: Show $L$ is lower-triangular (product of lower-triangular matrices).

## Project Structure

- [`CholeskyFactorization/Cholesky.lean`](CholeskyFactorization/Cholesky.lean) — the complete formalization
- [`lakefile.toml`](lakefile.toml) — Lake build configuration
- [`lean-toolchain`](lean-toolchain) — Lean version (v4.29.0)

## Dependencies

- [Lean 4](https://leanprover.github.io/lean4/) v4.29.0
- [Mathlib](https://github.com/leanprover-community/mathlib4) v4.29.0

Key Mathlib imports:
- `Mathlib.Analysis.Matrix.LDL` — LDL decomposition
- `Mathlib.Data.Real.Sqrt` — real square roots
- `Mathlib.LinearAlgebra.Matrix.Block` — block-triangular matrix machinery

## Building

```bash
lake build
```
