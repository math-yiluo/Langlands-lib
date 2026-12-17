# Geometric points of the affine kernel

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.11, p. 54,
uses an affine algebraic group in the exact sequence (3.11.1).
`PicardKernelModel f` packages such a group for a homomorphism \(f:J\to H\)
of smooth affine commutative groups over \(K[[t]]\). Its
`KernelPresentation` uses the Picard group law from contracted products
and the map given by extension of structure group along \(f\).
The group is commutative and affine, and its structure morphism is
locally of finite type, hence of finite type by affineness.

`incl` is a natural injective homomorphism on test algebras. The
presentation identifies its image with the fibre of the trivial framed
class. This is the group kernel of `picardMap`, since the class of
the identity loop is the identity. `kernelEquiv` gives the resulting
group isomorphism on every test algebra.

If \(f\) becomes an isomorphism on the punctured disc, `geometricEquiv`
identifies the quotient
\(H(L[[t]])/f(J(L[[t]]))\) with the points of the affine group for
every algebraically closed extension \(L/K\). It composes
`picardBoundaryEquiv`, using the field comparison for \(J\), with
the inverse of `kernelEquiv`. By `geometricEquiv_mk` the image of an
integral point under this identification followed by `incl` is its
boundary.

Over an algebraically closed ground field, `exists_of_kernel` uses
`PicardKernelStatement` to obtain a model of dimension `lieColength f`
for such a generic isomorphism. The hypothesis on the map of loop
classes in that statement follows from `isLoopMap_mapGroupOfTwists`.
This step is conditional on the affine kernel theorem.
