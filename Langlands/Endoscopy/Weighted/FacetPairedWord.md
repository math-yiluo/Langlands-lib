# Reduction of paired transporter words to torus and root lifts

For two charts with a common split chart at the origin, the proof uses two
properties of their integral models. `ReadsTorus` recovers the integrality of
every character of a torus point from the existence of an integral section.
`LiftsScaled` lifts the image of each normalized reflection word in every
restriction with prescribed reduction depending only on the ambient root.
The latter is imposed for the same family of reductions on both sides.

First, if a torus point is integral, the matching scalar values have the
same residue by `MatchedUnit.reduces`. Apply the torus property of both
models. Injectivity of the generic section map identifies the first lift
with the given section. Characters separate points of the split torus, so
the two reductions are equal.

`factor_word` works by induction on the common list, starting with the
trailing torus points. At each step `IsRootLift.factor` moves the current
torus point past the next letter. `MatchedTorus.adjust` matches the new
torus factors. Multiplying the lifted normalized letters on the left of
the sections for the tail preserves equality of reductions.

For `partner_coboundary`, pull the trailing torus points back to the two
subsystem charts and use the common word of `PairedTransporters`. After
factoring, combine the remaining torus point with the initial torus factor
and transport it back to the ambient chart. These operations respect all
character values. The resulting expression, including the left correction,
is a matched torus factor times an integral product. Cancel the latter from
the given section, transfer the resulting torus section and multiply back
by the second integral product. Its reduction is the original reduction.
