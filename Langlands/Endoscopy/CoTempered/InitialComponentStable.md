# Dense comparison for an irreducible restriction to the connected Levi

`InitialComponentStableStatement` treats the induction comparison in
`InitialComponentInduction.Position` when restriction of the coefficient
remains irreducible. This internal comparison is motivated by the duality and
Jacquet arguments in AGIKMS, Lemma 7.2.2 and §7.3.

Let $L$ be a local group with an open identity subgroup $K$ of index two.
Use the indicated nonarchimedean structures and a chosen outside involution
$\epsilon$. Take two parabolics $R,Q$ with a common Levi $M$ containing
$\epsilon$. Assume an `OppositeChart` for their restrictions to $K$ over a
nonarchimedean local field. Thus the chart identifies the restrictions with
a standard parabolic and its opposite, including the respective radicals and
the connected Levi $H=K\cap M$. Require each rational norm on the standard
Levi, transported to $H$, to be invariant under conjugation by $\epsilon$.

If $A$ is a smooth complex representation of $M$ whose restriction to $H$ is
irreducible and admissible, then `InitialComponentInduction.Generic R Q A`
holds. There is a family of continuous positive characters on $M$ such that
the two full normalized inductions of $A\chi$ are isomorphic for a dense set
of unramified characters $\chi$ for this family.
