# Elliptic orbital matching from averages modulo the centre

Let $G=\mathrm{GL}_r(F)$ over a nonarchimedean local field and let $E$ be
a locally split cover by the $n$th roots of unity. Write $P=G/Z(G)$,
$Q=E/Z(E)$ and $p:Q\to P$ for the natural projection. For functions $f,u$
on $G,E$, respectively, `HasKPCentralConjComparison` at $x\in G$ and
$\delta\in E$ is the identity
$$
\Delta(x^n)\int_Q u(t\delta t^{-1})\,d\mu(t)
=\Delta(x)\int_P f(sxs^{-1})\,d(p_*\mu)(s).
$$
Here $\Delta$ is `kpWeylDiscriminantFactor`. The intended $\delta$ is a
lift of $x^n$. The definition makes sense for any $\delta$.

Suppose $r>0$, $n\ne 0$ in $F$, $x$ is regular elliptic, lifts by the
section of its centralizer $T$ commute with $\delta$, both functions are
continuous and $\mu$ is Haar. Then `HasKPCentralConjComparison.to_identity`
deduces `KPHeckeIntegralIdentity` at this pair.

The proof uses `isHaarMeasure_map_kpCentralQuotientProjection` and the
map $i:P\to T\backslash G$ taking the class of $s$ to $Ts^{-1}$.
`exists_isCompact_centralConjugators` makes $i$ proper since $x$ is
elliptic. Hence $i_*(p_*\mu)$ is regular, and left invariance of $p_*\mu$
gives right invariance of this measure. The comparison of invariant quotient
measures shows that any regular right-invariant measure on $T\backslash G$
is a scalar multiple of it, including the zero measure. The ordinary orbit
function pulls back along $i$ to the ordinary integrand. The commutation
condition permits descent of the cover orbit function, whose pullback along
$i\circ p$ is the cover integrand by independence of the chosen lift of the
conjugator. Changing variables and multiplying by the same scalar on each
side proves the identity for the given quotient measure.
