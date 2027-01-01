# Comparison for extensions of a generically twisted coefficient

`InitialComponentLiftStatement` is an internal component group comparison
for the Jacquet and duality arguments motivated by AGIKMS, Lemma 7.2.2 and
§7.3. It treats a coefficient that remains irreducible on restriction.

Let $G$ be connected reductive over a nonarchimedean local field $k$ with
locally compact nonarchimedean group of points. Take represented parabolics
$P,Q$ with their Levi decompositions over $k$, the same map of the Levi $M$
into $G$, and $P(k)\cap Q(k)=M(k)$. Let $\sigma$ be an irreducible admissible
smooth complex representation of $M(k)$.

There is a nonzero polynomial in the finite coordinates of the rational
unramified characters of $M$ with the following property. For every twist
$\psi$ in its principal open set, take any locally compact nonarchimedean
group $Z$ with an open subgroup $K$ of index two, a chosen involution
$\epsilon$ in the other component and a topological group identification
$G(k)\simeq K$. Use two `IndexTwo.Parabolic` decompositions $R,S$ in $Z$ with
common Levi $H$ containing $\epsilon$. Require that under the identification,
$P(k),Q(k)$ and their radicals correspond to the restrictions of the two
parabolics and their radicals to $K$, and $M(k)$ to $H\cap K$.

For every smooth complex representation $A$ of $H$ whose restriction to
$H\cap K$ in these coordinates is isomorphic to $\sigma\psi$, the normalized
inductions of $A$ along $R$ and $S$ are isomorphic as representations of $Z$.
Existence of an extension of $\sigma\psi$ is not asserted.
