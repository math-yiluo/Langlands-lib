# Pullback and finite-base native descent, naturally

Let `k₀` be a finite field, `l ≠ char k₀` a prime, and `f : X ⟶ Y` a morphism over `k₀` of
separated `k₀`-schemes of finite type. Finite-base native descent
`WeilComplex.finiteBaseNativeDescent` of weil-conjectures sends a bounded constructible
`ℚ̄_l`-complex on the pro-étale site to its pullback to the geometric fibre, with the canonical
Frobenius structure, as a Weil complex. weil-conjectures proves, for each complex, that descent
commutes with pullback along `f` (`WeilComplex.finiteBaseNativeDescentUpperStarIso`). This
module proves the natural version.

## Results

- `weilComplexCondensedFullyFaithful k₀ l X`: the inclusion of Weil complexes into the derived
  category of pro-étale Weil sheaves, followed by the derived coefficient equivalence
  `ProEtaleWeilSheaf.derivedEquivCondensed k₀ l X`, is fully faithful. It is a composite of a
  fully faithful inclusion and an equivalence.
- `finiteBaseNativeDescentUpperStarCondensedIso f`: the two functors
  `finiteBaseNativeDescent ⋙ WeilComplex.upperStar f` and
  `finiteBaseTracePullback f ⋙ finiteBaseNativeDescent` become naturally isomorphic after this
  embedding.
- `finiteBaseNativeDescentUpperStarNatIso f`: the natural isomorphism

  `finiteBaseNativeDescent ⋙ WeilComplex.upperStar f ≅ finiteBaseTracePullback f ⋙ finiteBaseNativeDescent`

  of functors from `Dᵇc(Y)⟦ℚ̄_l⟧` to `WeilComplex k₀ l X`. Here `finiteBaseTracePullback f` is
  the pullback of bounded constructible complexes along `f`.

## Proof

All steps take place after the fully faithful embedding into condensed Weil objects. The
composite isomorphism `finiteBaseNativeDescentUpperStarCondensedIso f` is a chain of
associators and whiskerings of the following natural isomorphisms:

1. `ObjectProperty.liftFullSubcategoryCompιIso` and
   `ProEtaleWeilSheaf.upperStarMapDerivedCategoryCompIso k₀ l f` move the pullback of Weil
   complexes past the inclusion and the coefficient equivalence. The result is the derived
   pullback of condensed Weil objects.
2. `WeilComplex.finiteBaseNativeDescentComparison` on `Y` identifies descent, after the
   embedding, with the derived geometric-fibre functor of `geometricFiberWeilLowerStar`.
3. `Functor.mapDerivedCategoryCompIsoOfIso`, applied to
   `CondensedRing.upperStarCompGeometricFiberWeilLowerStarIso` for the Weil compatibility
   `CondensedRing.upperStarWeilCompatible`, exchanges pullback with the geometric fibre on the
   level of derived functors.
4. `CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory` identifies the derived functor of
   the pullback of sheaves with the left derived pullback. `ObjectProperty.liftCompιIso`, with
   `CondensedRing.boundedConstructible_leftDerivedUpperStar_obj_of_scheme`, identifies the latter
   with `finiteBaseTracePullback f` followed by the inclusion of bounded constructible
   complexes.
5. `WeilComplex.finiteBaseNativeDescentComparison` on `X`, inverted, returns to descent on `X`.

`finiteBaseNativeDescentUpperStarNatIso f` is the preimage of this composite under whiskering
on the right with the fully faithful embedding (`Functor.FullyFaithful.whiskeringRight` and
`preimageIso`).

## Instances

The module removes the instances `CategoryTheory.sfbRegularAbMonoidal` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived`, as
`Langlands.Correspondence.Laumon.FourierRealization` does. Then the derived categories in
step 3 are those of the Weil realization `weilRealization`. The local instances restate the
separatedness and finiteness hypotheses for the objects `Over.mk (X ↘ Spec k₀)` and
`Over.mk (Y ↘ Spec k₀)`, and provide `Fact (ringChar k₀).Prime`.

`#print axioms finiteBaseNativeDescentUpperStarNatIso` in the pinned environment reports only
`propext`, `Classical.choice` and `Quot.sound`.
