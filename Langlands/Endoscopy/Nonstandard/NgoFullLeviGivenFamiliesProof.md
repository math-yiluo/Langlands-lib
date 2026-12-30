# The Laurent identity for two given full Levi families

`Langlands.Endoscopy.Nonstandard.ngoFullLeviGivenFamilies` proves
`NgoFullLeviStatement` from `UnitTransferReduction`. The premise is Ngô's
nonstandard fundamental lemma (`Langlands.Ngo.NonstandardStatement`,
Theorem 1.12.7). The conclusion is `LaurentPairedInput` at a full Levi pair
for every pair of unramified families satisfying the local hypotheses.

The construction of a common `LocalPair` follows `NgoRealizationStepsProof`.
Use the given unramified quotient to obtain one torsor and geometric frame.
Descend both toral twists and choose their Weyl data. The unit conditions from
`pairedUnits` and compatibility of the two actions allow `toralDescent` to
give the paired isomorphisms of the Cartan spaces and their bases, with a
commuting square for the covers.

Take the paired points, charts and measures in `PairedAt`. Apply
`givenLaurentHalf` to each of the two supplied families. This uses the
corresponding parts of `GoodResidueCharacteristic` and `GoodAt`, unramifiedness
and the given measure compatibility. On each side we get an integral section,
a regular generic characteristic, a pinned orbit with cameral torus, and the
stable value as a half discriminant times the unit integral. This argument
requires no separate prime-to-characteristic condition on the order of the
unramified quotient group.

In the common frame, `pairedFrame` identifies the second lift with the image
of the first. The commuting cover square then identifies the two generic
characteristics after geometric pullback. The geometric projection is an
epimorphism, so the equality already holds on the generic fibre. Use these
identifications to form the local pair with the first integral section and
both pinned orbits.

The two cameral charts now lie over paired lifts. `pairedHaarTransport`
transports the original matching condition along the torus isomorphisms.
The two character identities from `givenLaurentHalf` express this condition
in the cameral charts, as required by Ngô's theorem. Apply that theorem to
obtain equality of the unit integrals. `pairedDiscriminant` identifies the two
half discriminants using regularity of the first point, and
`FullLeviTransferProof.coefficient_eq_one` gives transfer coefficient one.
Multiplication by the common half discriminant proves the stated identity.
