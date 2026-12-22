# A continuous section for the Shapiro construction

Kaletha, *Global rigid inner forms*, §3.5 and Appendix B, pp. 75–76,
uses representatives for $D\backslash G$ encoded by a retraction $r$.
For a continuous injection $\delta:D\to G$ of a compact group into a
profinite group, `ShapiroSection.ofInjective` gives a continuous function
with $r(1)=1$ and $r(\delta(d)g)=d\,r(g)$. Equivalently,
$\delta(r(g))^{-1}g$ depends only on the right coset and represents it.
The conclusion here concerns continuity. It does not prescribe the finite
quotient through which each projection of $r$ factors, as in Lemma B.2.

The construction adapts `Langlands.ProfiniteCohomology.exists_closed_transversal`
from `Langlands.Cohomology.Profinite.Coinduced.Quotient`. Put
$N=\delta(D)$. Consider closed sets meeting each left coset of $N$ in
one left coset of some subgroup $K\le N$, fixed throughout that set.
A descending chain has an intersection of the same kind, since compactness
preserves nonemptiness in each closed coset and we can intersect the subgroups.
Take a minimal such set $T$ by Zorn's lemma. If two of its points in the
same coset differ by a nonidentity element, choose an open normal subgroup
$U$ excluding that element. In each left coset of $KU$ select a left
coset of $U$. Intersecting $T$ with their union gives another such closed
set, with subgroup $K\cap U$, excluding at least one of the two points.
Thus $T$ meets each coset exactly once. This argument needs normality only
for $U$.

The continuous bijection $(d,t)\mapsto\delta(d)t^{-1}$ from $D\times T$
to $G$ is a homeomorphism by compactness. The first coordinate of its
inverse is equivariant. Right multiplication by the inverse of its value
at the identity normalizes it.
