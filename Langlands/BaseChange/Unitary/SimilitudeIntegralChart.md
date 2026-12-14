# Integral maximal-Witt charts over the totally real field

Let $M/k$ be totally complex quadratic over a totally real number field, and let $B$ be a central simple algebra of positive degree $n$ over $M$ with an involution of the second kind. For any finite $k$-basis of $B$, `IntegralBasis.eventually_integral_chart` gives an isomorphism
\[
 k_v\otimes_k B \simeq M_n(k_v\otimes_k M)
\]
at almost every finite place $v$ of $k$. It takes the specified centre to scalar matrices and the involution to the Hermitian adjoint for the antidiagonal Gram matrix. It takes the basis lattice to the matrices whose entries belong to the integers in every factor $M_w$ for $w\mid v$.

The proof uses `KottwitzUnramified.exists_integralUnramifiedChart` over rational primes. Its hypotheses hold outside a finite set by the integral splitting theorem over $M$, cofinite unramifiedness, and integrality of $1/2$ and the finitely many coefficients of the images of an $M$-basis under the involution. Finiteness of the fibres of restriction lifts this to almost every $v$.

For fixed $v$ restrict the family of matrix charts to the places over $v$ via `RelativeCM.cmLabel`. Decompose the source by `PlaceTensor.placeTensorEquiv` and reassemble each matrix entry by the inverse of `finiteTensorMap`. The pure tensor formula gives the identity on the centre, hence compatibility with $k_v$-scalars. Completed CM conjugation respects the embeddings of $k_v$ and intertwines the action on the CM field. Thus `RelativeCM.chart_conjugation` and the adjoint formula of the rational chart on $1\otimes b$ give the relative formula on those tensors. Linearity and additivity extend it to the full algebra. Finally `IntegralBasis.eventually_places_iff` converts the componentwise integral chart conditions into the claimed lattice identity.
