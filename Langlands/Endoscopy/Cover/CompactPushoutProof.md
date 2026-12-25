# Recognizing the compact pushout

`compactPushout` proves `CompactPushoutStatement`, including the pushout
description of the torus in T. Kaletha, *Covers of reductive groups and
functoriality*, arXiv 2209.14357v2, §2.3, pp. 20–21.

The relation subgroup is the continuous image of a compact group inside
a Hausdorff product. It is closed. The quotient is therefore locally
compact Hausdorff. Its projection to the base is open and quotient because
after composition with the quotient map it is a product projection
followed by the old open quotient map. Its compact kernel embeds as a
closed subgroup. Centrality follows from `centralPushoutExtension_central`.

For another extension with compatible maps, `centralPushoutLift` gives
the comparison homomorphism by multiplying the two images. It is continuous
by the quotient topology. `coverMap_bijective` proves injectivity by
restricting to the kernel and surjectivity by lifting the projection of an
element and correcting the lift by a kernel element. The comparison is
proper because its composite with the projection of the second extension
is the proper projection of the pushout, and its target is Hausdorff.
It follows that the bijection is a homeomorphism.

For the torus application both rows are topologically exact by
`dualPullbackExact`. The map `toFamily` preserves the torus point by
definition. On a kernel element its evaluation uses the negative
differential of the cochain, which equals the two-cocycle specified by the
index. Thus the kernel map is precisely `familyKernelMap`, and the general
comparison gives the assertion.
