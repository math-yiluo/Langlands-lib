# Change of group for local Picard functors

The comparison of integral models in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §3.8, pp. 48–49, induces a map of local Picard groups.
This module derives its group compatibility in the framed torsor formalism.

Let \(J\to H\) be a homomorphism of commutative affine group schemes on the
power series disc, both flat and locally of finite presentation. Given
`TwistedTorsorStatement`, `picardExtension` is a natural transformation of
the commutative group valued functors `Picard.functorOfTwists` for \(J\)
and \(H\). On forgetting the group structures one recovers
`mapGroupOfTwists` by `picardExtension_forget`.

For two equivariant maps of torsors along the homomorphism,
`FppfTorsor.Along.exists_product` composes their product with the quotient
map to the target contracted product. Equivariance makes this map balanced,
so `ContractedProduct.existsUnique_desc` descends it to the source
contracted product. On local lifts of a section the descended map is
equivariant by construction, and `local_lift_ext` gives equivariance
globally.

Evaluating this construction on the two framings proves
`Framed.Extends.product`. On representatives of quotient classes,
`Picard.mul_mk` then gives `extendClass_mul`. The trivial framing comes
from the identity loop and maps to the identity. These calculations hold
over every coefficient algebra. Naturality follows from `extendClass_natural`.
