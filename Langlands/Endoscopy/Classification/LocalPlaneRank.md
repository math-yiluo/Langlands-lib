# Detecting the connected dual in relative rank one

This calculation supplies the rank sign and label used in the
co-tempered character identities of
[Atobe, Gan, Ichino, Kaletha, Mínguez and Shin](https://arxiv.org/abs/2410.13504v3),
§5.4 (pp. 102–103). It uses the
[rational operator on packet representatives](LocalAubertOperators.md).
All representations in the calculation are pulled back along one chart
of the rational points.

For a subset $I$ of the simple relative roots, `pointTerm` is the
normalized induction of the normalized Jacquet module at $I$.
`OtherConstituent` says that $\sigma\ne\pi$ and that $\sigma$ is
an irreducible subquotient of the term at $\varnothing$.

## The coefficient at a second label

`dual_of_other` assumes at most one simple relative root. Write $S$ for
the set of those roots, $J$ for the cuspidal support index of $\pi$,
and $\widehat\pi$ for its connected dual. The term at $S$ has class
$[\pi]$ because the parabolic is the whole group and its radical is
trivial. The coefficient of $\sigma$ in the term at $\varnothing$ is
positive by the subquotient criterion for composition multiplicity.
Thus $S$ is nonempty. In rank one the exact class formula becomes

$$
[i_{\varnothing}r_{\varnothing}\pi]-[\pi]
  = (-1)^{|J|}[\widehat\pi].
$$

The coefficient of $\sigma$ on the left remains positive. An
irreducible class has coefficient one at its own label and zero
elsewhere. To use this for packet labels, the proof transports any
isomorphism of pullbacks back through the inverse chart. Consequently
$\widehat\pi=\sigma$ and $|J|$ is even. Since $J\subseteq S$, it is
empty. `minimal_rank` then computes the rank of the supporting Levi
as the ambient split torus rank by the [Levi rank formula](LocalAubertRank.md).

## The endpoint and the plane

With no simple roots the full term is the only term.
`dual_of_no_roots` reads off $\widehat\pi=\pi$ from its coefficient
at $\pi$. Again the support index is empty. `PlaneConstituent`
combines the two tests for a group of split rank $\lfloor d/2\rfloor$.
For $d\leq 2$ the number of simple relative roots is at most one,
so `planeConstituent_dual` gives the dual label, minimal support and
rank $\lfloor d/2\rfloor$.
