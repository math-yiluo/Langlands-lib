# Scalar extension on localized compatible atlases

`CompleteUltrametricField.localizedExtend_etale_quasiEtale` transports
`GroundFieldExtensionEtaleStatement` to the compatible localization. The
étale and quasi-étale predicates in the conclusion are the corresponding
predicates on the saturated images. The natural isomorphism
`localizedSaturationExtendIso` gives an isomorphism of arrows between the
scalar extension of the saturated image and the saturated image of the
extended arrow. Both predicates respect isomorphisms of arrows. The field
embedding provides the normed algebra structure on the target field.

`CompleteUltrametricField.t2Space_localizedExtend` uses an actual compatible
atlas representing the input space. Scalar extension of this representative
has Hausdorff underlying space by the extended chart intersection criterion
`IndexedAffinoidAtlas.GroundFieldExtension.t2Space_chartSystem`.

Berkovich proves étale preservation in *Étale cohomology for
non-Archimedean analytic spaces* (1993), Corollary 3.3.8, printed p. 63
(PDF p. 60). The registered source `berkovich-1993-etale-cohomology` has
SHA-256 `06b42aca1c8f237e607d2cf1f15a41fdc9718324a4dc9fd5bce66574254bb91c`.
Quasi-étale preservation is Lemma 3.1(i) of Berkovich, *Vanishing cycles
for formal schemes* (1994), printed p. 544 (PDF p. 6). The registered source
`berkovich-1994-vanishing-cycles-formal-schemes` has SHA-256
`f4f7bc00cc46a0a5f72a69d7bbb220bce1d3ed9fd465aeda629f37dfc054bed1`.
The transfer between atlas presentations uses the Library's localization
comparison. The Hausdorff proof uses the chart model of the scalar extension
described in §1.4 of the 1993 paper, printed p. 30 (PDF p. 27).
