# Restriction of the inducing coefficient on the outside coset

`ComponentEuler.InductionChart.ofParabolic` builds the chart used in
`ComponentTransfer` from a full parabolic $P=MU$ and an open subgroup $K$
of index two. This is an internal calculation for the single-piece case of
AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, Appendix B, in particular Proposition B.3.2(2a)
and the remark following Corollary B.3.3.

The data `IndexTwo.Parabolic` include the decomposition on the intersection
with $K$ and the inclusion $U\subset K$. The outside involution $\epsilon$
lies in $M$. The chart assumes that $P\cap K$ is closed in $K$ with compact
left quotient and that the full projection $P\to M$ is continuous. The
restricted projection is open because inclusion of the restricted Levi is
a continuous section. It commutes with conjugation by $\epsilon$ because
the full projection fixes $\epsilon$. The normalizing character is the
restriction to $K\cap M$ of the positive half-modulus on $M$. Its open
kernel pulls back from $M$ and conjugation invariance follows from its
extension to $M$.

For a smooth full Levi coefficient $A$, `inducing_eq` uses unimodularity of
$U$ to factor the half-modulus through the projection. Together with
`Parabolic.inducing₀` this gives equality of the two inducing representations
on $P\cap K$. `matches_of_inducing_eq` transports the function model across
that equality. `matches_ind` uses `Parabolic.stableIso_epsilon` to identify
the action on connected functions with

$$
f(k)\longmapsto A(\epsilon)f(\epsilon k\epsilon).
$$

`Matches.comap` transports a model along an equivalence respecting the
operators. In `matches_of_ind_equiv` the equivalence is given on the full
group, so it automatically respects the operator at $\epsilon$. Taking
$A$ to be the assigned full Levi coefficient gives the second clause of
`InducedModels` when the target is identified with its normalized induction.
The first clause concerns the longest graded pieces of a filtration and
requires separate identifications.
