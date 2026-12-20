# Haar integration in lifted triangular coordinates

For a `RealTriangularLift` with lift $b$, `triangular` is the closed subgroup
of lifted positive upper triangular elements. `triangularHomeomorph` identifies
it with $A\times N$, in the order of `KPTraceRealTriangularLift`. Left
multiplication by $b(s,v)$ adds $s$ to the diagonal coordinate $t$ and left
translates the unipotent coordinate by $a(-t) v a(t)$. The skew product of
these measure preserving translations preserves Lebesgue measure times any
sigma-finite left Haar measure on $N$. Thus the pushforward is left Haar
measure on the subgroup, as in the linear calculation of `RealLocalIwasawaHaar`.

Suppose $G$ is a second countable locally compact Hausdorff group and
$j:L\to G$ a continuous homomorphism from a compact group. If every element
of $G$ has the form $b(t,u)j(k)$, `exists_haar_chart` gives

$$ \mu=c\,( (t,u,k)\mapsto b(t,u)j(k))_*(dt\,d\nu(u)\,d\kappa(k)) $$

for any left Haar measures on $G,N,L$ as in the theorem and some $c>0$.
Indeed $j_*\kappa$ is Haar on the compact image and `CompactFactorization`
applies to the two subgroups. Neither uniqueness of the factors nor
injectivity of $j$ is needed.

If the two subgroups instead generate an open subgroup $H$ as their product,
`exists_haar_chart_restrict` gives the same formula for $\mu|_H$. Pull the
measure back to $H$ along the open embedding, apply the first formula there,
and push back to the ambient group.
