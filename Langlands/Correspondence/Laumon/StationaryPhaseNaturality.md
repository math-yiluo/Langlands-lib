# Naturality of the Fourier stalk comparisons at infinity

For a finite field, a prime invertible in that field, and an additive character with values
in the algebraic closure of the ℓ-adic numbers, the stalk comparison of Laumon (1987),
Proposition (2.3.3.1)(iii), at the geometric special fibre is natural in the bounded constructible
input. The proof uses the functoriality and triangle compatibility of the chosen
vanishing-cycles maps.

`InfiniteFourierStalkRestrictionNaturalityStatement` states the commutation on each
pullback stalk with the canonical maps of the chart kernel and the target complex.
The theorem `infiniteFourierStalkRestrictionNaturality` proves this statement.

Realizing the shifted proper direct image and commuting the shift past direct image give
a natural transformation. Its square pastes with the base-change square for trait
restriction. On the strict identity chart, the comparison also uses the naturality squares
of pullback and direct image composition and the counit for the chart map.
This proves naturality of the target comparison. Applying nearby cycles and pasting with
the nearby-cycles pushforward exchange and the second square of the morphism of
vanishing-cycles triangles proves naturality of the exchange to the special-fibre direct
image. Finally, naturality of the pullback composition and of the special-fibre counit
proves `infiniteFourierStalkRestriction_naturality`.
