# The operator for filtered twisted trace reduction

Write \(U_j(L)\) for filtration degree at most \(j\) in the enveloping
algebra of \(L\). The map `degreeTwistedTraceReductionMap` sends
\((v,t)\) in \(U_{n+1}(M)\times(L\otimes U_n(L))\) to \(U_{n+1}(L)\).
It adds the image of \(v\) under enveloping inclusion to the twisted
relation map on \(t\), which sends each \(x\otimes u\) to
\(\iota(x)u-u\iota(\sigma x)\).

The image of the tensor component in \(U(L)\) is exactly
`degreeTwistedTraceRelations`. Under \(L=M+(1-\sigma)L\), the bounded
word reduction expresses each degree-\((n+1)\) element as the sum of
a representative from \(U_{n+1}(M)\) and an element of this image.
This proves surjectivity.

The reduction map depends affinely on \(\sigma\). Its linear variation
acts through the tensor component, where it sends \(x\otimes u\) to
\(-u\iota(\sigma x)\). The domain and codomain are finite-dimensional
when \(L\) is finite-dimensional, by finiteness of the enveloping
filtration pieces and of tensor products. In this case the affine
formula can be used to vary the representative with the endomorphism.
