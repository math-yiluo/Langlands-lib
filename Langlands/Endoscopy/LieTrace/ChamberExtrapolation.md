# Extrapolation of lattice counts to the Arthur weight

`ChamberExtrapolationStatement` is an internal step toward the constant
term in Waldspurger, *Une formule des traces locale pour les algèbres de
Lie p-adiques* (1995), §V. It combines the cone formula of Arthur,
*A local trace formula* (1991), (3.8), with a fundamental domain average
and polynomial interpolation. The statement concerns Euclidean chamber
geometry and assumes a description of the finite lattice sections.

Let \(R,a\) be a root set and Levi space in a finite-dimensional real
inner product space, and let \(V\) be the relative space with Euclidean
measure \(\nu\). Choose an integer \(d\ge\dim V\) and heights \(H,K\)
for which \(-H,K\) are positive orthogonal sets. At node \(j+1\),
\(0\le j\le d\), write \(y_{j,P}\) for the projection to \(V\) of
\(-H_P+(j+1)K_P\).

The shift parameter is in a measurable abelian group \(T\) with measurable
addition and negation and an s-finite translation-invariant measure \(\mu\).
Let \(D,F\) be finite-measure fundamental domains for countable subgroups
\(\Lambda\subset T,\ \Gamma\subset V\), respectively, with \(D\) measurable
and \(\nu(F)>0\). A finite type \(W\) indexes measurable surjective additive
maps \(p_w:T\to V\) taking \(\Lambda\) into \(\Gamma\). Each chamber \(P\)
has a permutation \(\sigma_P\) of \(W\).

For every \(j,w,t\) with \(t\in D\), assume a positive orthogonal set
has projected points \(y_{j,P}-p_{\sigma_P(w)}(t)\), and a given finite
set \(A_{j,w,t}\) consists of exactly the elements of \(\Gamma\) in their
convex hull. Then the sums of the cardinalities over \(w\) are integrable
on \(D\). Writing \(c_j\) for the value at zero of the Lagrange basis
polynomial for node \(j+1\) among \(1,\ldots,d+1\), the conclusion is

\[
\sum_{j=0}^d c_j\int_D\sum_{w\in W}|A_{j,w,t}|\,d\mu(t)
=\frac{|W|\mu(D)}{\nu(F)}\,\mathrm{twistedWeight}(R,a,H).
\]

The common bound \(d\) permits the same coefficients in different relative
ranks. Only the positive nodes require a description of the shifted sets.
