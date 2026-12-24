# The derived group and the maximal central torus of a connected reductive group

This module proves four lemmas, in the namespace `Langlands.Stabilization.Elliptic.TwistedTorusDerived`, about a connected reductive group $G$ over a field $F$ and its derived subgroup $d : D \to G$ (`IsDerivedSubgroup d`). The proof of `TwistedTorusTransferStatement` in `Langlands.Stabilization.Elliptic.TwistedTorusTransferProof` uses them to pass from $G$ to $D$.

## `exists_centralTorus_decomposition`

Let $K$ be an algebraically closed field over $F$. There are a group $Z$ over $F$, a closed central subgroup $z : Z \to G$ and an integer $m > 0$ such that:

- every $g \in G(K)$ is $z(\zeta)\,d(e)$ for some $\zeta \in Z(K)$ and $e \in D(K)$;
- if $z(\zeta) = d(e)$ for $\zeta \in Z(K)$ and $e \in D(K)$, then $\zeta^m = 1$.

Proof. `IsDerivedSubgroup.exists_maximalCentralRelativeTorus_product` (module `Langlands.GroupScheme.Rational.TorusDerivedCentralRank`) gives a closed central subgroup $z : Z \to G$ such that the product map $\varphi : Z \times D \to G$, $(\zeta, e) \mapsto z(\zeta)\,d(e)$, is a central isogeny. On points with values in the algebraically closed field $K$, $\varphi$ is surjective with finite kernel (`IsIsogeny.pointsHom_surjective` and `IsIsogeny.finite_ker_pointsHom`, module `Langlands.AbelianScheme.AlgClosedIsogenyPoints`). This gives the first property, and $m$ is the order of the kernel. If $z(\zeta) = d(e)$, then $(\zeta, e^{-1})$ lies in the kernel, so its $m$-th power is $1$. The first coordinate of that power is $\zeta^m$.

## `isQuasiSplit_derived`

If $G$ is quasi-split, so is $D$. $D$ is smooth (`IsDerivedSubgroup.smooth_of_connected`, module `Langlands.GroupScheme.Derived.ConnectedSmoothness`) and connected (`derivedSubgroupConnectedness`, module `Langlands.GroupScheme.Derived.ConnectednessProof`). It is connected reductive (`IsDerivedSubgroup.isConnectedReductive`, module `Langlands.GroupScheme.Derived.MaximalTorusIntersectionReduction`). A geometric Borel subgroup of $G$ defined over $F$ meets the smooth connected normal subgroup $D$ in a geometric Borel subgroup of $D$ (`normalSubgroupIntersection`, module `Langlands.GroupScheme.Rational.NormalSubgroupIntersectionProof`).

## `exists_derived_maximalTorus`

A maximal torus $j : A \to G$ meets $D$ in a maximal torus of $D$. There are a commutative group $C$ and a maximal torus $c : C \to D$ such that $c$ followed by $d$ represents the intersection of the images of $d$ and $j$: `SubgroupFunctor.range (c ≫ d) = SubgroupFunctor.range d ⊓ SubgroupFunctor.range j`. This is the first part of `normalSubgroupIntersection` for the smooth connected normal subgroup $D$.

## `exists_factor_baseChange_of_range_eq_inf`

Let $b : S' \to S$ be a morphism of schemes and $d : D \to G$, $j : A \to G$, $c : C \to D$ homomorphisms of groups over $S$, with $d$ a closed subgroup and `SubgroupFunctor.range (c ≫ d) = SubgroupFunctor.range d ⊓ SubgroupFunctor.range j`. Let $x$ be a point of $D_{S'}$ over a test object over $S'$ whose image under $d_{S'}$ factors through $j_{S'}$. Then $x$ factors through $c_{S'}$.

Proof. The ranges and their intersection commute with base change (`SubgroupFunctor.range_baseChangeHom` and `SubgroupFunctor.inf_baseChange`, module `Langlands.GroupScheme.SubgroupBaseChange`). So $d_{S'}(x)$ lies in the range of $(d \circ c)_{S'}$ (Lean's `c ≫ d`), that is, $d_{S'}(x) = d_{S'}(c_{S'}(s'))$ for some $s'$. The closed immersion $d_{S'}$ is a monomorphism, so $x = c_{S'}(s')$.

## Relation to the sources

These are standard facts on reductive groups, here taken from Library theorems. The decomposition is Borel, *Linear algebraic groups*, 2nd ed. (1991), 14.2, Proposition (3): $G = C \cdot \mathscr D G$ with $C = Z(G)^\circ$ the connected centre, and $C \cap \mathscr D G$ is finite. For a connected normal subgroup $H$ of $G$, Borel's 11.14, Proposition (2), gives the Borel subgroups and maximal tori of $H$ as the identity components of the intersections of $H$ with those of $G$. The Library theorem `normalSubgroupIntersection` used above states this for smooth connected normal subgroups over a field, with the intersection itself representing the maximal torus.
