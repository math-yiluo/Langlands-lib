# Split rank and quasi-splitness of the derived cover

`Langlands.GroupScheme.derivedCoverRank` proves `DerivedCoverRankStatement`.
Let $G$ be connected reductive, $D$ its derived subgroup, $p:C\to D$ a
simply connected cover and $Z$ the scheme-theoretic center of $G$.

Choose a maximal split torus $S$ of $G$ containing the trivial cocharacter.
The theorem `simplyConnectedDerivedCoverSplitTorus` gives a compatible
maximal split torus $T$ of $D$ inside $S$. Choose a maximal central split
torus $A$ of $G$. Since it commutes with $S$, it factors through $S$ by
maximality. Now `derivedCentralSplitTorusProduct` gives a central isogeny
$$T\times A\longrightarrow S.$$

The split rank of $A$ equals that of $Z$. Indeed, $A$ factors through $Z$,
and each closed split torus in $Z$ factors through $A$ by centrality.
Both factorizations are closed immersions since their composites into $G$
are closed immersions. This proves the two inequalities directly from the
supremum definition of split rank.

Central isogenies preserve split rank, both for the displayed product and
for $p$. The split rank of the product is the sum of the ranks of $T$ and
$A$, by writing their split coordinates on a disjoint union of index sets.
Conjugacy of maximal split tori identifies the ranks of $G$ and $D$ with
those of $S$ and $T$ respectively. Substitution gives the asserted sum.

For quasi-splitness, take an adjoint quotient $G\to G_{\mathrm{ad}}$.
The induced map $D\to G_{\mathrm{ad}}$ is a central isogeny by the theorem
on derived subgroups of central surjections, since the adjoint group is
perfect. Quasi-splitness passes from $G$ to the quotient and lifts along
this isogeny and then along $p$.
