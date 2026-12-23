# Face comparison from a closed immersion of integral models

This module derives integral and Levi compatibility conditions for the
comparison of ordinary terms in Halleck-Dubé, Lemma 16.14, equation
(16.2.2), p. 154.

`IntegralModel.Hom.mem_lieLattice_iff` works over a domain and its
fraction field. A closed immersion of affine integral models cuts out
the Lie lattice in the generic Lie algebra by inverse image. The forward
inclusion is functoriality. Conversely, write an integral tangent vector
of the target as a dual-number point. If its generic point lies in the
source, the injection of the ring of dual numbers into the corresponding
ring over the fraction field implies that it factors through the closed
immersion. The lift reduces to the identity by monicity, so belongs to
the source Lie lattice.

`LocalLevi.FaceModel` uses such a closed immersion, with generic fibre
representing the centralizer of a torus cocharacter. It also specifies a
rational torus isomorphism compatible with the ambient inclusions and a
chosen change of geometric character coordinates. Suppose the original
pinning is integral, the cocharacter vanishes on the base Levi roots,
and every smaller ambient root is identified with a larger one in a way
that preserves and reflects membership in the base Levi.

Push a cocharacter cutting out the original base Levi through the torus
isomorphism. Naturality of the lattice pairing gives the zero set of the
pushed cocharacter. Its centralizer in the smaller group is therefore
the smaller base Levi. Its image in the larger group is the intersection
of the original base Levi with the face centralizer, hence the whole
original base Levi. The isomorphism of the two representatives of this
subgroup commutes with the torus inclusions by monicity. The integral
point and Lie lattice inverse image theorems finish the constructions
`FaceModel.embedding` and `FaceModel.torus`.
