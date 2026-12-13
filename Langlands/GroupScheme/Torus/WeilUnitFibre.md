# The unit group on a field fibre

Let $A\to R\to P$ be a tower with all three algebra extensions finite projective. Let $G$ be an affine group scheme locally of finite type over $R$, equipped with an isomorphism to the group of units of $P$ over $R$. For any field $k$ over $A$, `AffineWeil.weilUnitFibreIso` identifies the $k$-fibre of the restriction of $G$ to $A$ with the group of units of $k\otimes_A P$ over $k$.

This is the comparison used in `AffineWeil.isInducedTorus_baseChange_of_weilGm`. Restrict the given isomorphism, apply `WeilGmTransitivity.iso` to replace the iterated restriction with a single one, pull back to $k$, and apply `WeilGm.algebraBaseChangeIso`. When $G$ is commutative, `commWeilUnitFibreIso` gives the same comparison in commutative group schemes. The isomorphisms require only finite projectivity. Formal étaleness of $P$ over $A$ supplies the additional hypothesis for inducedness in `FiniteEtaleInduced`.
