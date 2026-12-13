# Descent to compact Cartans along real roots

Knapp, *Representation Theory of Semisimple Groups* (1986), printed pp. 434–436 and 462, compares character exponents on different Cartans in the proofs of Theorems 12.6 and 12.26(a). This module derives the existence of the weight transport used for this comparison from compact conjugacy and the inverse Cayley transform.

## Finding a real root

`compactRegularDirections` consists of the elements in the compact part of a Cartan on which every root is nonzero. If a theta-stable Cartan has no real roots, the imaginary part of each root is nonzero somewhere. It vanishes on the split part, so its restriction to the compact part is a nonzero real form. Avoiding finitely many kernels gives a compact regular direction.

Suppose a compact Cartan is given. As in `CompactCartanConjugacy`, maximize the involution trace pairing of the compact orbit of a regular compact direction with a fixed regular element of the given compact Cartan. Differentiating along the bracket of the two elements at a maximum forces the bracket to vanish. The regular centralizer identities and equality of Cartan dimensions then identify the conjugated Cartan with the compact Cartan. Conjugation back preserves the compact algebra. Thus a noncompact theta-stable Cartan must have a real root.

## Transport by induction

For an inner type group, `exists_cartanWeightTransport` starts with a compact Cartan, a positive system there and a finite dimensional complex Lie algebra representation. It gives simultaneous transport of parameter central characters and tensor weights to every theta-stable Cartan. The compact case uses conjugation. Otherwise choose a real root triple and pass to its inverse Cayley Cartan. Its split dimension is one less, so induction supplies the transport to that Cartan. The single-step transport of `InnerCartanTransport` finishes the construction.
