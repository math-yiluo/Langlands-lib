# The norm-one quotient package for a given invariant measure

Let `G¹ = HarrisUnitaryGroup n I d` be the norm-one group and `Δ` a subgroup of `G¹`, and give
the left coset space `Δ \ G¹` its Borel σ-algebra. The Library's structure
`HarrisUnitaryQuotientL2 n I d Δ` packages a finite measure on `Δ \ G¹`, a unitary right action
of `G¹` on `L²` of that measure with continuous orbits, and an injective equivariant embedding of
the smooth functions on `Δ \ G¹` into that `L²` space. The Library's `harrisUnitaryQuotientL2`
builds such a package from a finite quotient measure satisfying the Weil formula for Haar
measure on `G¹` and counting measure on a discrete `Δ`.

This module builds the package from any measure with the properties that the construction
actually uses: a finite, open-positive, right-invariant measure on a compact `Δ \ G¹` whose
right regular action has continuous orbits. No Weil formula relating it to Haar measure on
`G¹` is assumed.

## Definitions and results

* `harrisUnitaryQuotientL2OfInvariantMeasure n I d Δ m hm horb`: assume that `Δ \ G¹` is
  compact, and that `m` is a finite measure on `Δ \ G¹` that charges every nonempty open set.
  Let `hm` state that every right translation `Δ x ↦ Δ x g` preserves `m`, and `horb` that every
  orbit map `g ↦ R(g) f` of the right regular representation `R = quotientRightRegular Δ m hm`
  on `L²(m)` is continuous. The package has measure `m` and right action `R`. Its smooth
  embedding sends a smooth function `f` to the class of `f` in `L²(m)`. A continuous function on
  the compact space `Δ \ G¹` is square integrable for the finite measure `m`.
* `harrisUnitaryQuotientL2OfInvariantMeasure_measure`: the package's measure is `m`.
* `harrisUnitaryQuotientL2OfInvariantMeasure_rightAction`: the package's right action at `g` is
  `R(g)`.
* `harrisUnitaryQuotientL2OfInvariantMeasure_smoothEmbedding_coeFn`: the smooth embedding of `f`
  agrees with `f` almost everywhere.

## Proof of the package axioms

* Each `R(g)` preserves norms (`norm_quotientRightRegular_apply`), hence inner products, by
  polarization.
* `R(g) f` is almost everywhere `Δ x ↦ f(Δ x g)` (`quotientRightRegular_coeFn`).
* The smooth embedding is injective: if two smooth functions have the same class, they agree
  `m`-almost everywhere. Both are continuous (`continuous_harrisUnitarySmoothQuotient`), and `m`
  charges nonempty open sets, so they are equal.
* The smooth embedding is equivariant: the smooth right action sends `f` to
  `Δ x ↦ f(Δ x g)`. Its class agrees almost everywhere with `R(g)` applied to the class of `f`,
  because right translation by `g` preserves `m` and so preserves almost-everywhere equality.
