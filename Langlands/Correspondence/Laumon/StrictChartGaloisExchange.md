# Galois compatibility of pushforward exchange on strict charts

For strict charts of an end trait, a morphism between the original charts induces maps of the
strict charts and their geometric generic and special fibres. These maps commute with the
arithmetic Galois automorphisms. The commutation is checked by composing with the pullback
projections at each level. On the special fibres the commuting square is
`strictChartSpecialGaloisSquare` from the module `VanishingCyclesNaturalProperExchange`.

For sheaves of condensed modules, the square law for nearby-cycles pushforward exchange is the
right mate of the square law for pullback exchange, by the counit identities for the two
base-change maps. Inserting the descent maps of a complex pulled back from the arithmetic
chart gives `strictChartPushforwardExchange_comp_nearbyCyclesAction`. The action on the
strict direct image uses the total-space base-change map and the action on the strict pullback.

The strict and generic chart commutation laws are in [Coherence of derived pullbacks](DerivedPullbackGaloisCoherence.md). The equation on special fibres is `strictChartSpecialGaloisSquare.w`.
