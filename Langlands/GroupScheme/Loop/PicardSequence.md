# Exactness for a morphism of disc groups

`HasPicardSequence f r` packages the exactness and dimension assertions
used in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.11,
p. 54. It applies to a morphism \(f:J\to H\) of smooth affine
commutative groups over \(K[[t]]\). It requires a generic isomorphism
and an affine commutative group of finite type over \(K\) of dimension
\(r\) presenting the kernel of extension of structure group.

For every coefficient algebra the inclusion is injective with image
the kernel. Classes on the right lift after faithfully flat extension,
as do kernel elements through the boundary on integral points. Over
algebraically closed extensions the map is surjective, and the inclusion
on the quotient \(H(L[[t]])/fJ(L[[t]])\) agrees with the boundary
through `PicardKernelModel.geometricEquiv`.

`hasPicardSequence_of_dim` assumes the local representative and affine
kernel statements over an algebraically closed field. It uses
`lieColength_of_dim` from `ModelDimension` with the specified common
model, and `PicardKernelModel.exists_of_kernel` to compute the dimension.
The exactness and lifting properties follow from `PicardKernelModel`
and `PicardBoundary`.
