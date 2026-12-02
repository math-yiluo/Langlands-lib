# Galois-compatible root pinnings by integral generators

Module `Langlands.GroupScheme.IntegralModel.IntegralGaloisRootPinning`, namespace
`Langlands.GroupScheme`.

## `RootPinning.exists_integral_galoisCompatible`

Let `k → K` be fields, `G` an affine group scheme over `k`, `G_K` its base change, and
`q : RootPinning i P b` a root pinning of a torus inclusion `i` into `G_K` for a root datum `P`
and base `b`. Suppose that a homomorphism `ρ : Aut_k(K) → Perm(b.support)` is compatible with the
semilinear Galois action on Lie algebras:
`Lie.baseChangeGaloisEquiv k K G σ (q.rootVector a) = q.rootVector (ρ σ a)`.
Let `A ⊆ K` be a discrete valuation ring with fraction field `K` and `ϖ` an irreducible element
whose image in `K` is fixed by every `σ`. Let `Λ` be an `A`-submodule of the generic Lie algebra
`GenericLie A G_K` that is mapped into itself by every `σ`, and let `x a` (for `a` in the
support of `b`) be nonzero vectors of the weight spaces of `i` for the roots `P.root a` whose
multiples in `Λ` are exactly their `A`-multiples.

Then there are a root pinning `q'` for the same `i`, `P`, `b` and units `u a` of `A` with
`q'.rootVector a = u a • x a`, and `q'` is again compatible with `ρ`.

**Proof.** Weight spaces of simple roots are one-dimensional (the trivializations of `q`), so
`q.rootVector a = d • x a` with `d ≠ 0` (`exists_smul_eq_of_finrank_eq_one`), and
`IntegralLineRescaling.exists_zpow_smul_eq` gives `n a ∈ ℤ` and a unit `u a` with
`ϖ^{-n a} • q.rootVector a = u a • x a`, the exponent being characterized by the multiples of
`q.rootVector a` lying in `Λ`. Since `σ` preserves `Λ` (and so does `σ⁻¹`, using
`Lie.baseChangeGaloisEquiv_mul` and `Lie.baseChangeGaloisEquiv_one`), fixes `ϖ`, and sends
`q.rootVector a` to `q.rootVector (ρ σ a)`, the two membership patterns coincide and
`n (ρ σ a) = n a`. The new trivializations are those of `q` composed with multiplication by
`ϖ^{-n a}` (`LinearEquiv.smulOfUnit`), which remain compatible with `ρ` because the exponents are
constant on `ρ`-orbits and `σ` is semilinear.

## `RootDatum.mem_support_iff_of_neg`

Let `e` be an involution of the root indices of an integral root datum `P` with
`P.root (e j) = -P.root j`, and `b`, `c` two bases such that `c.IsPos (e j) ↔ b.IsPos j`. Then
`e i ∈ c.support ↔ i ∈ b.support`. The proof applies
`RootPairing.Base.mem_support_iff_positive_indecomposable` to both bases: positive indecomposable
roots correspond under `e`, since `e` negates sums of roots.

These are derived results; they add no axiom.
