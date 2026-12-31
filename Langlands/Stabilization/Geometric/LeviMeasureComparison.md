# Constancy of induced volumes and comparison of stable sums

Arthur, *A stable trace formula I. General expansions*, §1, pp. 16–22,
uses normalized orbital integrals (1.4), their regular stable sums (1.6)
and induction (1.7). `LeviMeasureComparisonStatement` tests whether a
single scalar compares two such sums by using the volume factors of
parabolic integration.

Assume the volume profile and regular comparison statements with their
prerequisites, including the radical cell statement. Let $D$ supply the
integration data and $C$ realize normalized constant terms on every
component. Assume the invariant adjoint identity, smooth approximation
in the Levi, smoothness and compact support modulo the center of its
tests, and regular normalizations of both distribution bases.

Let $\delta$ be a regular stable class of the Levi with a lift mapping
into a member of the regular stable class $\epsilon$ of the ambient
group. A volume profile exists. In **any** such profile write $\alpha$
and $\beta$ for the two complex units giving the basis ratios, and
$q(b)$ for the induced volume of the ordinary orbit $b$ in $\delta$.
For $l\in\mathbb C$ the equality
$$
 S_M(\delta,g)=l S_G(\epsilon,f)
$$
for every pair $(f,g)$ related by `I.constantTerm` holds if and only if
$\alpha l=q(b)\beta$ for every $b$. Thus some such $l$ exists if and
only if $q$ is constant. This criterion leaves constancy to be checked
for the measures in use.

Suppose $R$ is a set of regular stable Levi classes whose sums detect
stable nullity of Levi tests. If every $\delta\in R$ has a match as
above and a constant volume profile, then `StableRestriction` at any
part $p$ is equivalent to support of unipotent induction at $p$.
