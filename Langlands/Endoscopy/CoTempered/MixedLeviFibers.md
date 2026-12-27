# Repeated labels in the inducing packet

`Langlands.Endoscopy.CoTempered.MixedLeviFibersStatement` is an internal normalization criterion for the smaller induction in [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §7.6, pp. 132–137](https://arxiv.org/abs/2410.13504v3). The smaller residual parameter in that argument can be mixed. A normalization theorem restricted to co-tempered parameters cannot be applied solely on the basis of the decrease in degree. The criterion uses the product trace at the identity Weyl element and makes sense for any presentation.

Fix an operator system `R` and a presentation `p`. Assume `B.Paired p.residual`, including the sign property for every occurrence, and ECR2 at the residual key. Require `PacketCoordinates.SignedData R p`. This comprises the normalized unit and natural composing translates at each inducing class, a single system of twists and Levi factors with signed lifts, involutive automorphisms on the GL factors, and the product trace comparison for every Weyl element and residual vector.

In addition, `MixedLeviInvolutions R p` requires the actual extensions at Weyl element one to be involutions at the image of the residual Arthur vector and at the image of each individual residual block generator, for every inducing class. These tests are separate hypotheses on the extensions.

Then the residual pairing is constant on the occurrences of each label. The action satisfies `Normalized R p`, including multiplicativity of the extensions. At the identity Weyl element every residual component acts by the corresponding pairing on the inducing space (`ResidualScalars R p`). The result allows repeated labels and makes no assertion of multiplicity one.
