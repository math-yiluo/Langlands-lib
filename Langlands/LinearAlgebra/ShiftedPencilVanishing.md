# Vanishing of a graded system with an injective pencil of shift maps

This module proves a linear-algebra lemma used in the Library's proof of
Enriques–Severi–Zariski vanishing `H¹(X, L⁻ᵐ) = 0` for `m ≫ 0`
(`Langlands.AlgebraicGeometry.Picard.AmpleInverseFirstCohomologyVanishingStatement`;
Stacks Project, Lemma 33.48.2, tag 0FD8, for `F = 𝒪_X`). There the spaces are
`H¹(X, L⁻ᵏ)` and the maps are induced by multiplication with two sections of `Lᵃ`. The
Stacks proof ends differently: after embedding `X` in projective space it shows that the
dimensions of the spaces `H¹` stabilize and finds one section whose multiplication map is both
zero and injective on the stabilized spaces. The lemma here, an eigenvalue argument for a pencil
of injective maps, is an internal derivation that replaces that step.

## Statement

`eventually_subsingleton`: let `K` be an algebraically closed field, `a > 0`, and
`U k` (`k : ℕ`) finite-dimensional `K`-vector spaces with linear maps
`A k, B k : U (k + a) → U k` such that `A k ∘ B (k + a) = B k ∘ A (k + a)` for all `k`.
Assume

- some `k₀` with `A k` injective for all `k ≥ k₀`, and
- for every scalar `c`, some `k₁` (depending on `c`) with `B k - c • A k` injective for all
  `k ≥ k₁`.

Then `U k` is a subsingleton (the zero space) for all sufficiently large `k`.

The hypothesis `a > 0` is necessary: for `a = 0`, `U k = K`, `A k = id` and `B k`
multiplication by `k` (in characteristic zero) satisfy the other hypotheses while no
`U k` vanishes.

## Proof

1. *Dimensions.* `exists_eventually_shift_eq` shows that a sequence `D : ℕ → ℕ` with
   `D (k + a) ≤ D k` from `k₀` on satisfies `D (k + a) = D k` from some `k₁ ≥ k₀` on. The
   proof applies `exists_eventually_const_of_antitone` (a nonincreasing natural-number
   sequence is eventually constant) to the window sums
   `S k = D k + D (k + 1) + ⋯ + D (k + a - 1)`, which satisfy
   `S (k + 1) + D k = S k + D (k + a)` and so are nonincreasing. Applied to
   `D k = dim U k` (nonincreasing along shifts by `a` because `A k` is injective), it makes
   `A k` injective between spaces of equal dimension, hence bijective, for `k ≥ k₁`.
2. *Pencil eigenvalues.* `pencilEigenvalues A B k` is the set of scalars `c` with
   `B k v = c • A k v` for some nonzero `v : U (k + a)`.
   - `pencilEigenvalues_shift_subset`: by the commutation relation, if `A (k + a)` is
     injective then a pencil eigenvalue at `k + a` (with vector `v`) is one at `k` (with
     vector `A (k + a) v`).
   - `pencilEigenvalues_finite`: where `A k` is bijective, the pencil eigenvalues at `k` are
     eigenvalues of the endomorphism `(A k)⁻¹ ∘ B k` of `U (k + a)`, a finite set (Mathlib's
     `Module.End.finite_hasEigenvalue`).
   - `pencilEigenvalues_nonempty`: where `A k` is bijective and `U (k + a)` is nontrivial,
     that endomorphism has an eigenvalue since `K` is algebraically closed
     (`Module.End.exists_eigenvalue`), giving a pencil eigenvalue at `k`.
3. *Finiteness.* Let `Λ` be the union of the pencil eigenvalue sets at `k₁, …, k₁ + a - 1`,
   a finite set. By strong induction on `k`, stepping down by `a > 0` with step 2, every
   pencil eigenvalue at any `k ≥ k₁` lies in `Λ`.
4. *Conclusion.* Choose `k₂ ≥ k₁` beyond the injectivity bounds of `B k - c • A k` for the
   finitely many `c ∈ Λ`. For `j ≥ k₂`, if `U (j + a)` were nontrivial, step 2 would give a
   pencil eigenvalue `c` at `j` with a nonzero vector `v`; then `c ∈ Λ` and
   `(B j - c • A j) v = 0`, contradicting injectivity. Hence `U k = 0` for `k ≥ k₂ + a`.
