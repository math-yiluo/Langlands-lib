# Reverse coefficient maps for transport of associated sheaves

`Langlands/Shimura/Coefficients/EtaleTransportReverse.lean`, namespace
`Langlands.Shimura.Coefficients.EtaleTransportDatum`.

An étale transport datum `t : EtaleTransportDatum f Y Y' M M'`
(`Langlands.Shimura.Coefficients.EtaleAssociatedTransport`) along an étale map `f : Z ⟶ X`
consists of a common finite geometric torsor `t.cover` over `Z` mapping equivariantly to the base
change `f^* Y` and to `Y'`, and an equivariant coefficient map `t.coefficient : M.V ⟶ M'.V`. Its
transport map `t.sheafMap hY'` goes from the restriction along `f` of the sheaf associated with
`(Y, M)` to the sheaf associated with `(Y', M')`. This module constructs a map in the opposite
direction from an equivariant map `c' : M' ⟶ M` (restricted to the deck group of the common
cover), and shows that if `t.coefficient` and `c'` compose to `n` in one order, the transport map
and the reverse map compose to `n` in the same order.

## Declarations

- `sourceComparison t`: the comparison of the restriction along `f` of the source associated
  sheaf with the sheaf associated with the common cover and the restricted module
  `Action.res _ t.toSourceGroup M` (base change of the associated sheaf,
  `etaleConstantAssociatedPullback`, followed by the cross-cover map with identity coefficients).
- `targetComparison t`: the cross-cover comparison of the target associated sheaf with the sheaf
  associated with the common cover and `Action.res _ t.toTargetGroup M'`.
- `isIso_sourceComparison t hY`: the source comparison is invertible when `Y` is a finite
  geometric torsor (by `etaleAssociatedCoverComparison`, applied to the base change of `Y`, which
  is again a finite geometric torsor).
- `etaleCrossCoverMap_eq_comp`: a cross-cover map with coefficient map `c` is the cross-cover map
  with identity coefficients followed by the map of `c` on associated sheaves.
- `sheafMap_eq`: `t.sheafMap hY'` is `t.sourceComparison`, then the map of the coefficient map
  on the sheaf associated with the common cover, then the inverse of `t.targetComparison`.
- `reverseMap t hY c'`: for `c' : res M' ⟶ res M`, the map
  `targetComparison ≫ (map of c') ≫ inv sourceComparison` from the target associated sheaf to the
  restriction of the source associated sheaf.
- `sheafMap_reverseMap`: if `t.coefficient ≫ c'.hom = n • 𝟙 M.V`, then
  `t.sheafMap hY' ≫ t.reverseMap hY c' = n • 𝟙 _`.
- `reverseMap_sheafMap`: if `c'.hom ≫ t.coefficient = n • 𝟙 M'.V`, then
  `t.reverseMap hY c' ≫ t.sheafMap hY' = n • 𝟙 _`.

## Proofs

`sheafMap_eq` rewrites the cross-cover map in the definition of `sheafMap` with
`etaleCrossCoverMap_eq_comp`, which itself follows from the composition law
`etaleCrossCoverMap_comp` and `etaleCrossCoverMap_sameCover`. For the two composites, write both
maps through the comparisons with the common cover: the comparisons in the middle cancel
(`IsIso.inv_hom_id`), the two coefficient maps combine by functoriality of the associated sheaf
functor to the map of `n • 𝟙`, which is `n • 𝟙` because that functor is additive, and the
outer comparisons cancel (`IsIso.hom_inv_id`). The hypothesis on the underlying linear maps is
promoted to the equivariant maps with `Action.Hom.ext`.
