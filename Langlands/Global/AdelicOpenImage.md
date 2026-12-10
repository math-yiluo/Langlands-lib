# Finite components of open adelic images

Let \(f:G\to H\) be a homomorphism of affine group schemes over a
number field \(F\). Suppose the induced map on adelic points is open.
Its range, equipped with its open subgroup structure, is `openImage`.

If \(f:G(F_v)\to H(F_v)\) is surjective at every finite place,
`ofFinite_mem_range_of_isOpenMap` puts the embedded finite adelic
group \(H(\mathbb A_{F,f})\) in `openImage`. The finite-place lifts
give an adelic preimage of each finite truncation by taking the
identity outside the truncation. `AdelicLocalDensity` proves that these
truncations converge in the adelic topology. The open subgroup
is closed, so it contains their limit.

Assume also that every point of \(H(F\otimes_{\mathbb Q}\mathbb R)\)
is a product of the image of a rational point on the left and the
image of an archimedean point of \(G\) on the right.
`exists_mul_map_inv_mem_rationalSubgroup` then writes every
\(y\in H(\mathbb A_F)\) as \(d f(b)\) for \(d\in H(F)\) and
\(b\in G(\mathbb A_F)\). The proof removes the rational and
archimedean factors on the left. The residual point has trivial
archimedean component and lifts by the finite adelic result.
