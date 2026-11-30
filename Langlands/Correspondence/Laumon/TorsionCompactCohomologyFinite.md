# Finiteness of compactly supported cohomology with finite field coefficients

Let `k` be a field, `Y` a scheme locally of finite type over `k` whose structure morphism
`f : Y ⟶ Spec k` has a compactification (`HasCompactification f`), `Λ` a finite field whose
characteristic differs from that of `k`, and `G` a constructible étale sheaf of `Λ`-modules on
`Y`. This module proves that the groups

`H^i_c(Y_k̄, G) = torsionCompactCohomology Λ f G i`

of [`EulerPoincare`](EulerPoincare.md) are finite-dimensional over `Λ` and that only finitely
many of them are nonzero. Here `Y_k̄ = Y ×_k k̄` is the geometric fibre, with `k̄` the algebraic
closure of `k`, and `G` is pulled back to it along `f.geometricFiberProj`.

These are the first two clauses of `TorsionEulerPoincareStatement` in
[`EulerPoincare`](EulerPoincare.md) (Raynaud 1965, §3, Théorème 1, p. 133), stated here for every
`Y` locally of finite type over a field and every constructible `G`, not only for a finite
locally constant sheaf on an open of a curve over a finite field. A finite locally constant sheaf
is constructible by weil-conjectures's `Scheme.IsFiniteLocallyConstantSheaf.isConstructibleSheaf`.

## Statements

- `natCast_ringChar_ne_zero_of_ringChar_ne`: if `ringChar Λ ≠ ringChar k`, then the
  characteristic of `Λ` is nonzero in `k`. The characteristic of the finite field `Λ` is a prime
  `ℓ`. If `ℓ = 0` in `k`, then `ringChar k` divides `ℓ`, so it is `1` (impossible in a field) or
  `ℓ`, against the hypothesis.
- `hasInvertibleExponent_spec_of_ringChar_ne`: under the same hypothesis `Spec k` satisfies
  weil-conjectures's `HasInvertibleExponent Λ`. The exponent is `ℓ = ringChar Λ`, which is `0` in
  `Λ` and a unit in `k = Γ(Spec k, 𝒪)`.
- `boundedConstructibleFiniteTor_singleFunctor_upperStar_geometricFiberProj`: for a
  constructible `G`, the pullback of `G` to `Y_k̄`, placed in degree `0`, lies in `D^b_{ctf}`
  (weil-conjectures's `Etale.DerivedCategory.boundedConstructibleFiniteTor`).
- `finiteDimensional_torsionCompactCohomology`: every `H^i_c(Y_k̄, G)` is finite-dimensional over
  `Λ`.
- `finite_support_finrank_torsionCompactCohomology`: the set of `i` with
  `dim_Λ H^i_c(Y_k̄, G) ≠ 0` is finite.

The last two theorems assume that `f` is locally of finite type and has a compactification,
`ringChar Λ ≠ ringChar k` and that `G` is constructible. `TorsionEulerPoincareStatement` needs
`HasCompactification` for the inclusion of an open of a proper curve. The Library obtains it from
the Nagata compactification instance of weil-conjectures, which has no proof holes:
`#print axioms TorsionEulerPoincareStatement` lists only `propext`, `Classical.choice` and
`Quot.sound`.

## Proofs

All the substance is in weil-conjectures, commit `a25955cde4f85f67bef3149a6efc3efe20c22132`.

- `D^b_{ctf}` membership. The pullback of a constructible sheaf is constructible
  (`Scheme.IsConstructibleSheaf.upperStar`). A constructible sheaf in degree `0` is a bounded
  constructible complex (`Etale.DerivedCategory.boundedConstructible_singleFunctor_obj`). Over a
  field of coefficients every bounded constructible complex has finite Tor amplitude
  (`Etale.DerivedCategory.finiteTorAmplitude_of_boundedConstructible_of_field`).
- Invertible exponent on `Y_k̄`. It holds on `Spec k`, as above, and passes to `Y_k̄` along the
  morphism `Y_k̄ ⟶ Y ⟶ Spec k` by `HasInvertibleExponent.of_hom`.
- Finiteness and boundedness. `k̄` is separably closed. The structure morphism
  `Y_k̄ ⟶ Spec k̄` (`f.geometricFiberToAlgebraicClosure`) is locally of finite type, as a base
  change of `f`; this is an instance in weil-conjectures's
  `WeilConjectures.AlgebraicGeometry.GeometricFrobenius`, imported through
  [`EulerPoincare`](EulerPoincare.md). It has a compactification by the instance in
  [`EulerPoincare`](EulerPoincare.md). So
  `Etale.finite_compactlySupportedCohomology` gives that each `H^i_c` is a finite `Λ`-module, and
  `Etale.isZero_compactlySupportedCohomology_of_lt` gives integers `a ≤ b` outside of which
  `H^i_c` is zero. In the second theorem the support of `i ↦ dim_Λ H^i_c` lies in `[a, b]`,
  because a zero module has dimension `0`.

`#print axioms` of both theorems lists only `propext`, `Classical.choice` and `Quot.sound`.
