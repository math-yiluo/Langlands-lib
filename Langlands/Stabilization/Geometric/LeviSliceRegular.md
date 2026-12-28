# Smoothness and support of the radical integral

This is a regularity lemma for the ordinary induction pairing in
Arthur, *A stable trace formula. I. General expansions*, §1, pp. 13–18
and 22–23, especially (1.7). The compact conjugations in the pairing
produce a family of integrals on the Levi before one takes their mean.

`GeometricTests.RegularPart` on a height component requires the inverse
central character law, `SmoothAtPart` at every point, and compact support
modulo the central torus. Here support means the closure of the nonzero
set on that component. Smoothness uses local archimedean matrix entries
as in `SmoothOnDomain`. The predicate imposes no finite compact type
condition and makes no assertion of membership in a specified Hecke
space.

`LeviSliceRegularStatement` fixes Levi integration data, a source
component, the radical cells hypothesis and a smooth target test compact
modulo the central torus. Write $F$ for its restriction to the associated
target component, $\iota$ for the inclusion of the source height group,
$U$ for the radical, $K$ for the compact averaging group and $\delta$
for the modulus of the Levi action on $U$. For $k\in K$ put
$$
 s_k(x)=\delta(\iota x)^{1/2}\int_U F(k^{-1}(\iota x)u k)\,du
$$
using the specified Haar measure on the radical. Then each $s_k$ satisfies
`RegularPart` for the source component. There is a single compact set
in the source height group whose translates by the source central torus
cover the supports of all the $s_k$.
