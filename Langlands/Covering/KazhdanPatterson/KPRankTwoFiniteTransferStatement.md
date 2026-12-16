# Normalized finite-place transfer for rank two

`KPRankTwoFiniteTransferStatement` uses a twist-zero `KPTraceCoverData` over a
number field containing a primitive $n$th root of unity. Fix continuous ring
isomorphisms with continuous inverses between the two models of each finite
completion. Let $V$ be a finite set of finite places whose complement is tame
for the cover. Choose local splitting data and covering Haar measures $\mu_v$
at the places of $V$.

The statement asks for positive real numbers $s_v$ such that projection sends
$\mu_v$ to $s_v$ times the ordinary Haar measure `kpLinearCompletionHaar` in
these coordinates. For $c_v=\texttt{kpMatchedTraceScale}(K_v,2,n,0,s_v)$
the required product formula is

$$
\texttt{kpInfinitePowerScale}(K,2,n)\prod_{v\in V}c_v=\prod_{v\in V}s_v.
$$

At each such $v$ every anti-genuine test must have an ordinary orbital match.
For **every** match $f_v$ the test $c_v f_v$ must give `KPLinearTraceTransfer`,
which compares the two local distributions for all admissible character lifts.
Thus the measures and the scalars are fixed before any tests or lifts are chosen.

This internal assertion takes the local conclusion used in
`kpLinearOrbitalWeight` and the product identity of `kpMatchedTraceScale_product`
in the rank-two twist-zero setting. It treats even and odd $n$ together.
The infinite factor here is an arithmetic number. The assertion concerns
neither existence of an archimedean transfer nor convergence of global traces.
