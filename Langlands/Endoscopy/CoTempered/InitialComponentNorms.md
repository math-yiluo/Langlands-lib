# Unramified twists across the two components

`InitialComponentNormsStatement` concerns a topological group $G$ with
an open subgroup $H$ of index two and an involution $\epsilon$ outside $H$.
Let $\nu_j$ be any family of continuous homomorphisms from $H$ to the
positive real numbers, each invariant under conjugation by $\epsilon$.
There are continuous homomorphisms $\mu_j$ on $G$ that extend them and take
value one at $\epsilon$.

For a family of norms, `unramifiedCharacters` consists of the continuous
complex characters trivial on the common kernel of that family. The statement
also gives an isomorphism of topological groups from this character space for
$\nu$ to the one for $\mu$, using the compact-open topologies. Each image
character restricts to the given character on $H$ and is trivial at
$\epsilon$. The assertion includes the empty family.

This elementary extension result is motivated by the comparison of induction
and duality in AGIKMS, Lemma 7.2.2 and §7.3. It lets one transport dense
families of twists from the identity subgroup of a Levi meeting both
components. The invariance condition on the norms is a hypothesis here.
