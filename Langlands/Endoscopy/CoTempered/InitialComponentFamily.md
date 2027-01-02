# Opposite induction for irreducible coefficients on a Levi of an index-two group

`InitialComponentFamilyStatement` provides the generic induction comparison
in `InitialComponentRoute.Coordinates` without a choice of restriction type.
It is an internal step in the Aubert and Jacquet calculations motivated by
AGIKMS, Lemma 7.2.2 and §7.3.

Let $L$ be a local group with open identity subgroup $K$ and index-two
data including an outside involution $\epsilon$. Use the given
nonarchimedean group structures on $L$ and $K$. Suppose two parabolics
$R,Q$ with common Levi $M$ have an `OppositeChart` over a nonarchimedean
local field. This identifies their restrictions to $K$ with the standard
and opposite parabolics, including their radicals and the Levi $H=K\cap M$.
Assume either $M\subseteq K$, or $\epsilon\in M$ and every rational Levi
norm in the chart, transported to $H$, is invariant under conjugation by
$\epsilon$.

For every irreducible admissible smooth complex representation $A$ of $M$,
there is a family of continuous positive characters of $M$ with the
following property. Among the continuous complex characters $\chi$ trivial
on their common kernel, those for which the two full normalized inductions
of $A\otimes\chi$ are isomorphic form a dense set. This is
`InitialComponentInduction.Generic`. It gives no assertion at a specified
twist, and the family can depend on $A$.
