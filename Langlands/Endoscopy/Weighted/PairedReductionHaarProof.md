# Comparing reduction measures on paired tori

`pairedReductionHaar` proves
[PairedReductionHaarStatement](PairedReductionHaar.md). Let $T,U$ be the
two tori over $F$ with positive subgroups $P,Q$, and let $p$ be the residue
characteristic. Assume `GoodPrime ψ p` and `CompatibleTori ψ e d` in the
supplied character coordinates.

## The two prescribed masses

Write a rational character vector on the first side as $\psi^* y$.
For each inertia element $\sigma$, compatibility gives
$\sigma(\psi^*y)=\psi^*(\sigma y)$. By injectivity, $\psi^*y$ is fixed
by $\sigma$ exactly when $y$ is. Thus the pullback restricts to a linear
isomorphism between the inertia fixed subspaces. Their dimensions agree,
so the prescribed masses agree as well. Write $m$ for their common value.

## A bijection on the positive subgroups

By `torusRealization` there are homomorphisms $f:T\to U$ and $g:U\to T$
representing $n\psi^*$ and $n(\psi^*)^{-1}$ with $n$ prime to $p$. Both
composites are multiplication by $n^2$. The formula for the value of a
sum of morphisms on a rational point gives
$$
  g(f(x))=x^{n^2},\qquad f(g(y))=y^{n^2}.
$$
The maps on points are continuous and preserve powers and the identity.
They therefore preserve convergence of the $p^k$-th powers to the identity,
giving $f(P)\subseteq Q$ and $g(Q)\subseteq P$.

By [`torusPositive_properties`](TorusPositiveProof.md), both subgroups
are open and pro-$p$. By `proPPower` the $n^2$-th power map is bijective
on each. Thus $g\circ f$ is injective on $P$, so $f$ is injective there.
For any $y\in Q$, choose $z\in Q$ with $z^{n^2}=y$. Then $g(z)\in P$
and $f(g(z))=y$, proving surjectivity onto $Q$.

## Matching and the common scalar

By `torusHaar` one may test `PairedHaar` using this particular $f$.
The subgroup $P$ is compact and open and $f$ is injective on it with open
image $Q$. Thus `MatchesHaar.image_eq` gives $\mu(P)=\nu(Q)$ for matching
measures. Conversely, this equality for Haar measures makes $P$ a witness
for `MatchesHaar`. In particular the reduction measures $\mu_0,\nu_0$
match, since each assigns mass $m$ to its positive subgroup.

For any matching pair $\mu,\nu$, the common mass $a=\mu(P)=\nu(Q)$ is
positive by openness and finite by compactness. The proof converts it to a
nonnegative real using finiteness. By [`reductionHaar`](ReductionHaarProof.md),
$m>0$. Applying `haarMeasure_unique` at $P$ expresses $\mu$ and $\mu_0$
as $a$ and $m$ times the same measure of mass one on $P$. The calculation
at $Q$ uses the same two masses. Hence
$$
  c=a/m>0,\qquad \mu=c\mu_0,\qquad \nu=c\nu_0.
$$
