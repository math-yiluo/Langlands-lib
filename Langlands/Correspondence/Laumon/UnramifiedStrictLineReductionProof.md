# The unramified line on the strict charts from the line on points: proof

The module `Langlands.Correspondence.Laumon.UnramifiedStrictLineReductionProof` proves
`UnramifiedStrictLineReductionStatement`
(`Langlands.Correspondence.Laumon.UnramifiedStrictLineReductionStatement`) as the theorem
`Langlands.Henniart.Laumon.unramifiedStrictLineReduction`: the three statements

- `UnramifiedLineGeometricTrivialStatement`,
- `UnramifiedLineResidueScalarStatement` (both in
  `Langlands.Correspondence.Laumon.UnramifiedLineGeometricPointStatement`), and
- `PointUnitScalarStatement` (`Langlands.Correspondence.Laumon.PointUnitScalarStatement`)

imply `UnramifiedStrictLineStatement`
(`Langlands.Correspondence.Laumon.VanishingBaseLineReductionStatement`). The route is that of
Laumon (1987), (2.1.2) and Remarque (2.1.2.1), printed p. 152, and (2.5.2), printed p. 165: a
lisse sheaf on a field is the Galois module of its geometric fibre, so the unramified line is
trivial on the strict charts, and the Galois action on it at a rational point is the character.

Write `Λ = Profinite.padicAlgClRingObj ℓ`, `L = unramifiedLineComplex ℓ χ` and `L(a)^*` for the
derived pullback along `a`.

## Dualizability

`L` is the complex in degree zero of the lisse sheaf `unramifiedLine k ℓ χ`, whose underlying
module object is locally free (`IsAdicLisseSheaf.isLocallyFree`); dualizability is
`isDualizable_singleFunctor_obj_of_isLocallyFree`
(`Langlands.AlgebraicGeometry.ProEtaleLisseCohomologyDualizable`).

## Triviality on the strict charts

For a chart `f : X ⟶ Spec (endRing k)`, the ring identity
`Spec (endStrictRingHom k) ≫ endTraitBase k = Spec (strictConstantsHom k) ≫ Spec (endConstantsHom k)`
holds by `congr 1` after `Spec.map_comp`, and with `pullback.condition` it factors the map of the
strict chart to `Spec k` as `strictChartStructure`, then `Spec (strictConstantsHom k)`, then
`Spec (endConstantsHom k)`. The field `endConstants k` is algebraically closed
(`isAlgClosed_endConstants`), so `UnramifiedLineGeometricTrivialStatement` trivializes the
pullback of `L` to it. The abstract lemma `nonempty_iso_unit` of
`Langlands.Correspondence.Laumon.UnramifiedStrictLineCoherence` combines this trivialization
with the two composition isomorphisms `leftDerivedUpperStarCompOfEq` of the factorizations and
the unit comparison of the monoidal functor `L(strictChartStructure ≫ Spec (strictConstantsHom k))^*`
into an isomorphism `strictBaseLine f Λ L ≅ 𝟙`.

## The action at rational points

Fix a rational point `x₀` over the closed point, a trivialization `t` of `strictBaseLine f Λ L`,
`σ'` in the absolute Galois group of `k((t))` with restriction `σ = completionRestriction k σ'`, a
complex `C` on the special fibre and a degree `n`. The proof

1. unfolds `specialBaseLineActionScalar` and `specialFibreAction` (`delta`), which exhibits the
   endomorphism of the unit as the descent datum of `strictChartProjection` along the Galois
   action, restricted to the special fibre through the pullback comparison of the square
   `(traitNearbyModelGalois f σ _).commSq_i`, and carried to the unit by `t`;
2. replaces the composition isomorphism along `strictChartGalois_projection` and that pullback
   comparison by variables with their defining equations (`generalize_app`, from
   `Langlands.Correspondence.Laumon.VanishingCyclesMapsReduction`), so that the kernel does not
   unfold them;
3. applies `homology_point_descent_eq_smul` of
   `Langlands.Correspondence.Laumon.UnramifiedStrictLineCoherence` with the point
   `x = rationalStrictChartPoint x₀ hx₀`, the square `rationalStrictChartPoint_galois`
   (`x ≫ s_σ = Spec τ ≫ x` for the residue automorphism `τ = strictResidueGalois σ`), the
   identity `rationalStrictChartPoint_base` below, the identity
   `strictResidueGalois_spec_comp_baseHom` (`Spec τ` fixes `Spec k̄ ⟶ Spec k`), the scalar
   `χ(σ')` from `UnramifiedLineResidueScalarStatement`, and `PointUnitScalarStatement`.

The auxiliary lemma `UnramifiedStrictLine.rationalStrictChartPoint_base` states that `x`, followed
by the special fibre inclusion, the chart projection and `f ≫ endTraitBase k`, is
`Spec (strictResidueBaseHom k)`. It follows from `rationalStrictChartPoint_i_projection`, the
hypothesis `x₀ ≫ f = Spec (endResidue k)` and `endClosedPoint_base`.
