# Invertibility of the Fourier restriction maps

This module proves the exchange and invertibility assertions of the
[Fourier trait restriction statement](FourierTraitRestriction.md) for the charts of Laumon (1987),
(2.3.2.1)(iii), p. 160, and (2.3.3.1)(iii), p. 161. The construction uses the ambient derived
base change map of weil-conjectures.

`fourierStrictRestrictionIsPullback` pastes the pullback of the projection to the henselian
trait with the pullback along the morphism from the strict trait. For any trait that satisfies
`IsPointedFourierStrictTarget`, the lower horizontal map is weakly étale by the strict-localization
isomorphism and `weaklyEtale_strictLocalizationToBase'`. The upper horizontal map is its base
change. `isFourierStrictExchange_of_isPointedFourierStrictTarget` then applies
`isIso_baseChangeMap_of_weaklyEtale` to obtain the exchange isomorphism for every commutative
condensed coefficient ring.

`isIso_finiteFourierTraitRestrictionMap` and `isIso_infiniteFourierTraitRestrictionMap` use this
isomorphism at the shifted kernel. In each map, the other two factors are the pullbacks of the
ambient pushforward identification and the pushforward shift comparison. Both factors are
isomorphisms. `isIso_infiniteFourierGenericRestrictionMap` composes the inverse geometric
generic comparison with the pullback of the strict restriction isomorphism to the chosen
geometric generic point.
