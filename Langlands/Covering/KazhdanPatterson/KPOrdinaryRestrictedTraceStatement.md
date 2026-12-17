# Ordinary restricted traces on discrete summands

`KPOrdinaryHaarScale K c` specifies the normalization of global Haar measure by testing boxes with integral finite components. Their volumes equal the archimedean volumes times the positive real number $c$. The archimedean measure comes from the matrix chart, and every finite Haar measure gives the integral subgroup volume one before transport to the arithmetic completion.

`KPOrdinaryRestrictedTraceStatement` assumes `KPRankTwoLocalResidualStatement` and such a normalization. For any finite set $V$ and the indicated continuous isomorphisms of completions, integrate a smooth compact archimedean kernel $g$, a tuple $f$ of Schwartz–Bruhat functions at $V$, and integral subgroup indicators elsewhere. The discrete compression is trace class.

Let $P$ be any irreducible subrepresentation of the ordinary canonical space for $\mathrm{GL}_2$ with nonzero trace weight for at least one such test. There is an irreducible unitary representation $\sigma$ of the infinite matrix group with an isometric occurrence in $P$. For every tuple of irreducible admissible local representations $\tau_p$ occurring in $P$, the weight for all these tests is

$$
c\,\operatorname{tr}\sigma(g)\prod_{p\in V}\Theta_{\tau_p}(f_p).
$$

The containing set of subspaces in the definition of the weight only needs to contain $P$. This formulation of restricted trace factorization combines the exact summand factorization for the canonical quotient with the residual trace class criterion. It keeps the normalization explicit so that it can be cancelled in passing to a product of operators.
