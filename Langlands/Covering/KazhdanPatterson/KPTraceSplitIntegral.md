# Integration along a split factor

Suppose $e:G\simeq P\times M$ is an isomorphism of topological groups.
For a continuous compactly supported test $k$ on $G$, `kpTraceSplitAverage`
integrates $k(e^{-1}(p,m))$ over $p$ with Haar measure $\alpha$. Given Haar
measures $\eta$ on $G$ and $\mu$ on $M$, let $c$ be the Haar scalar of the
pushforward of $\alpha\times\mu$ by $e^{-1}$ relative to $\eta$.
`kpTraceSplitAverage_integral` gives, for a continuous Hilbert-space-valued $F$,

$$\int_M \left(\int_P k(e^{-1}(p,m))\,d\alpha(p)\right) F(m)\,d\mu(m)
= c\int_G k(g) F(e(g)_2)\,d\eta(g).$$

The formula follows from uniqueness of Haar measure, change of variables
and Fubini applied to a continuous compactly supported integrand.
For a strongly continuous unitary action on $M$, take $F$ to be an orbit
map. `RealizesCut.traceClass_of_split` constructs the operator on $G$ by
`integratedIsometricAction` for the pulled-back representation. If this
operator is trace class, scalar multiplication and `RealizesCut.traceClass`
then give trace class of the cut operator on $M$ for the averaged test.

The intended splitting is by determinant norm and the quotient by split
scalars. In general `exists_kpTraceSplitEquiv` uses continuous homomorphisms
$\delta:G\to P$ and $q:G\to M$, with $q$ surjective. A section $j$ of
$\delta$ with image $\ker(q)$ implies bijectivity of $(\delta,q)$ by
adjusting any lift in its first coordinate. The open mapping theorem gives
continuity of the inverse. For right invariant $\alpha$,
`kpTraceSplitAverage_apply` translates the first coordinate and computes
the average at $q(g)$ as the integral of $k(j(t)g)$ over $t$.
