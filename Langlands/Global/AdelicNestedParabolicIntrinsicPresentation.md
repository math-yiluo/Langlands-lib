# Intrinsic standard presentations of nested parabolics

The parabolic inside the target Levi in Delorme, *On the spectral theorem of Langlands*
(2023), Section 4.2, can be read in the standard family intrinsic to that Levi. The supported
inner split torus and generic cocharacter are those of `AdelicIntrinsicStandardFamily`.

`range_intrinsicParabolic` identifies the original inner parabolic with the pullback of the
smaller ambient parabolic along the outer Levi embedding. The proof first compares the
parabolic inclusions on every test scheme, then uses the section of the supplied projection.
`intrinsicPresentation` retains those outer maps and replaces the inner parabolic, radical
and Levi by the corresponding intrinsic standard schemes.
`exists_intrinsicPresentation_leviIso` shows that the new inner Levi maps to the same
inducing Levi of the ambient family through the isomorphism `intrinsicNestedLeviIso` of
`AdelicIntrinsicStandardFamily`.
If the ambient compact gives Iwasawa coverage for the minimal parabolic and its intersection
with the outer Levi is maximal compact there, `intrinsicPresentation_isIwasawaCompact` gives
inner Iwasawa coverage with that intersection.
