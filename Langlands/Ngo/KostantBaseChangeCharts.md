# Pullback isomorphisms for a Kostant pair

Apply the scheme comparison of `EtaleCoordinateChange` over the new base
to the pulled back coordinates and the new coordinates. The composition
isomorphism for `Over.map` identifies their split points. Adjunction
identifies the resulting isomorphism on the pulled back scheme with a
bijection `overPoints` on points, natural in the test scheme.

For the group and Lie scheme the transition rules are those of
`CentralizerFrames`. For the invariant base, transport the action on the
toral quotient to the root datum of the pinning by `toralBaseIso`.
The chart identities for `TwistedSpace` and naturality of the adjunction
give exactly this rule. The three pullback isomorphisms together give the
unique `BaseChangeCharts` with the prescribed values in frames. This is a
comparison of the schemes before checking the structural maps.
