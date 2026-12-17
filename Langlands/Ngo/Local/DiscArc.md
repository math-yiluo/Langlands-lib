# An arc over the residue field of the disc

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§3.7–3.8,
pp. 47–49, uses a geometric disc and a parameter generically outside
the discriminant. This module relates the scheme parameter of
`Local.AffineSpringer` to the algebra coordinates used for the conductor
and the normalization. The group is split over \(k\), and the residue
field \(K\) of the disc can be any extension of \(k\).

For a pinning with root datum \(P\), write \(A_k\) for
`toralInvariants k P`. The map `discCoordinates` is the homomorphism
\(A_k\to K[[t]]\) corresponding to the scheme parameter. Its compatibility
with \(k\) follows by applying the faithfulness of `Spec` to the triangle
over \(\operatorname{Spec}k\). The flat scalar extension isomorphism
\(K\otimes_k A_k\simeq A_K\) from `toralScalarExtension` gives
`extendArc`, hence `discArc`, by extending this homomorphism \(K\)-linearly.
`extendArc_apply` identifies its effect on functions defined over \(k\).

The product of the roots commutes with extension of coefficients.
Thus `discArc_discriminant` identifies the two evaluations of the
discriminant. At the zero prime of \(K((t))\), membership in the regular
open says that this evaluation has nonzero image. This proves
`discArc_regular`. The characteristic bound also passes to \(K\), since
the root datum is unchanged and the fields have the same characteristic.
