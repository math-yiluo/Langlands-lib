# The unramified line on the strict charts

The module `Langlands.Correspondence.Laumon.UnramifiedStrictLineProof` proves
`UnramifiedStrictLineStatement` (module
`Langlands.Correspondence.Laumon.VanishingBaseLineReductionStatement`) as
`unramifiedStrictLine`, at the universe of the finite field. For every finite field `k`, prime
`ℓ` and unramified `ℓ`-adic character `χ` of the absolute Galois group of `k((t))`:

- the complex `unramifiedLineComplex ℓ χ` is dualizable;
- for every chart `f : X ⟶ Spec (endRing k)` of the end trait, its pullback to the strict chart
  (`strictBaseLine`) is isomorphic to the unit;
- for every trivialization `t` of that pullback, every rational point `x₀` of `X` over the
  closed point, every `σ'` in the Galois group and every complex `C` on the strict special fibre,
  the endomorphism `C ≅ C ⊗ 𝟙 ⟶ C ⊗ 𝟙 ≅ C` induced by `specialBaseLineActionScalar` acts on
  every cohomology group of the stalk complex at the lift of `x₀`
  (`rationalStrictChartPoint`) as multiplication by `χ(σ')`.

## Proof

The theorem is the implication `unramifiedStrictLineReduction`
(`Langlands.Correspondence.Laumon.UnramifiedStrictLineReductionProof`, proving
`UnramifiedStrictLineReductionStatement`) applied to its three inputs:

1. `unramifiedLineGeometricTrivial`
   (`Langlands.Correspondence.Laumon.UnramifiedLineGeometricTrivialProof`, proving
   `UnramifiedLineGeometricTrivialStatement`): the derived pullback of the unramified line
   complex to every separably closed field is the unit;
2. `unramifiedLineResidueScalar` (`Langlands.Correspondence.Laumon.UnramifiedLineResidueScalar`,
   proving `UnramifiedLineResidueScalarStatement`): for every trivialization `T` of the
   pullback of the line to the strict residue field, the endomorphism `pullbackTransportScalar`
   of the unit built from the residue automorphism of `σ'` and `T` multiplies the degree-zero
   cohomology of the point stalk complex by `χ(σ')`;
3. `pointUnitScalarAction` (`Langlands.Correspondence.Laumon.PointUnitScalarProof`, proving
   `PointUnitScalarStatement`): if an endomorphism `s` of the unit on `Spec F` multiplies the
   degree-zero stalk cohomology of the unit by a constant scalar `c`, then for every complex `C`
   on `Spec F` the endomorphism `C ≅ C ⊗ 𝟙 ⟶ C ⊗ 𝟙 ≅ C` induced by `s` multiplies every stalk
   cohomology group of `C` by `c`.

The theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Source

Laumon (1987), (2.1.2) and Remarque (2.1.2.1), printed p. 152, and (2.5.2), printed p. 165;
Henniart (1988), §4.3. The unramified line of `χ` is a lisse sheaf on `Spec k` that becomes
constant over a separable closure, on which the Galois group acts through its residue quotient
by `χ`; its pullback to the strict charts is therefore trivial, and the arithmetic action of
`σ'` on a trivialization is the scalar `χ(σ')`.
