# Rational cosets of open adelic images in tori

For a homomorphism \(f:G\to H\) of group schemes over a number field \(F\),
`infiniteMap` is the continuous homomorphism on points over the infinite adele
ring. If \(G\) and \(H\) are affine and the map on full adelic points is open,
`isOpenMap_infiniteMap` proves that the archimedean map is open. The proof
pulls an open set back along the source projection and projects its image
along the target projection. The product decomposition identifies the
result with the image of the original set at infinity.

For an affine torus \(T\) over \(\mathbb Q\),
`denseRange_infinite_rational_of_isTorus` proves density of the diagonal
rational points in the infinite adelic points. It transports
`torusRealApproximation` through the group point and ring point comparison
and the continuous algebra equivalence between \(\mathbb R\) and the
infinite adele ring of \(\mathbb Q\). Evaluation on regular functions checks
that the rational point maps agree under this transport.

For an affine \(G\) and an open adelic map induced by \(f:G\to T\),
`exists_infinite_mul_image_of_isTorus` writes each archimedean point as the
product of a rational point on the left and an archimedean image on the right.
The rational point is chosen by density in the open coset of the
archimedean range. If \(f\) is also surjective on points at every finite
completion, `exists_mul_map_inv_mem_rationalSubgroup_of_isTorus` applies the
finite lifting argument in `AdelicOpenImage` to give the same factorization
on full adelic points.
