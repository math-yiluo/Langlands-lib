# Adelic tests from local factors

Let $G$ be an affine group scheme locally of finite type over a number
field $F$. For an infinite place $w$, `IsArchimedeanTestAt` requires
continuity and compact support on $G(F_w)$, together with plot smoothness
of the pullback along the projection from the archimedean point group.

Suppose a function factors as in `IsAdelicFactorization` at the infinite
places and a finite set $S$ of finite places. Assume the infinite factors
satisfy `IsArchimedeanTestAt`, the factors in $S$ are locally constant and
compactly supported, and the level system is uniformly integral with
every adele in the levels almost everywhere. If the subgroups outside $S$
at finite places are compact open, `isAdelicTestFunction_of_factorization`
proves the function is an adelic test.

## Origin and proof

This version of `AdelicGroupPoints.isAdelicTestFunction_restrictedProduct`
handles factorizations in which the recorded levels at the selected primes
are immaterial. At each such prime, `placeGroupPoints_totallyDisconnectedSpace`
and van Dantzig's theorem give a compact open replacement. Finitely many
changes preserve uniform integrality and eventual membership. Only unchanged
subgroups appear in the indicator.

In coordinates given by a topological group isomorphism to a finite product,
`hasCompactSupport_chartProduct` bounds the support of the product by the
product of the local closed supports. `isLocallyConstant_chartProduct` uses
continuity of the projections and `GlobalizationTensor.isLocallyConstant_finsetProd`.
At infinity use `InfiniteAdelicGroupPoints.completions` for compact support
and multiply the smooth functions along each plot. Splitting the product
over the disjoint sum of places then identifies the function with the
restricted product in the cited theorem.
