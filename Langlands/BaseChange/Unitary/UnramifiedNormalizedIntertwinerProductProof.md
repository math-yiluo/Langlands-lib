# Projective multiplication of normalized self-intertwiners

For a unitary unramified character \(\chi\), let \(w,v\) stabilize \(\chi\).
The proof of `unramifiedNormalizedSelfIntertwinerProduct` applies
`unramifiedNormalizedSelfIntertwinerProduct_of_uniform` to the Borel Iwasawa decomposition,
uniform existence and the uniform cocycle law.

For each of \(w,v,wv\), compare the given normalized operator with the uniformly normalized
one supplied by `unramifiedUniformSelfIntertwinerExistence`. For any input vector, use the
representative, direction and flat section witnessing the given normalization. Both operators
then give the same limit at each point of the distinguished compact subgroup. By
`unramifiedBorelIwasawaDecomposition` and the covariance of induction, these values determine
the output vector on the whole group. Hence each given operator is uniformly normalized.
Now `unramifiedUniformSelfIntertwinerCocycle` yields \(A_{wv}=A_w\circ A_v\), so the
complex unit in the projective law can be taken to be \(1\).

This is the stabilizer case of the composition law in Keys, *Reducibility of unramified
unitary principal series and class-1 representations*, §2, printed p. 398. The spherical
scalar used in the normalization is given by Casselman, *The unramified principal series
of p-adic groups I. The spherical function*, Theorem 3.1, printed p. 397.
