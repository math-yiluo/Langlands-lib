# Conjugation of the local traits in the Harris point count

Let \(F/E\) be a CM extension and \(v\) a finite place of \(F\) above the
rational prime \(p\). Integer conjugation sends the complement of the prime
ideal of \(v\) onto the complement of the prime ideal of \(\bar v\).
`cmConjugatePlaceTraitRingEquiv` therefore localizes conjugation to a ring
isomorphism. Its spectrum gives `cmConjugatePlaceTraitIso`, from the trait
at \(\bar v\) to the trait at \(v\).

The two trait maps to the prime-local base come from
`HarrisKottwitzConjugateTrait` and `HarrisKottwitzPointCountGeometry`.
`cmConjugatePlaceTraitIso_hom_base` compares them by evaluating the two
localization maps on the ring of integers. `cmConjugatePlaceResidueIso`
comes from the induced isomorphism of residue fields, and
`cmConjugatePlaceResidueIso_hom_closed` identifies the composites through
the closed points.

For every scheme over the prime-local base, `cmConjugatePlaceModelIso`
identifies base change along the conjugated trait map with base change
along the trait map at \(v\). `cmConjugatePlaceClosedModelIso` restricts the
comparison to the closed fibres over the residue field isomorphism. Both
comparisons are isomorphisms of pullbacks and are natural in morphisms of
the original schemes. The two projection identities prove naturality
and specify the map on the closed fibres.
