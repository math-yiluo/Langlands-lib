# Based comparison of Galois scalar extensions

The scalar-extension predicate in `Admissible.ScalarExtension` expresses
the rational-point equivariance, affine direction, and Galois fixedness of
the map in Kaletha and Prasad, *Bruhat–Tits Theory*, §7.9.2.
`IsGaloisScalarExtension.basedComparison` transports this predicate along
compatible isomorphisms of the groups, the split tori and the centralizing tori.

The source comparison intertwines the rational-point actions and has the
quotient derivative induced by the split-torus isomorphism. The proof uses
naturality of cocharacter base change to match this derivative with the
transported direction upstairs. Naturality of Galois conjugation on characters
and points carries the fixedness of each original chart point to its image.
