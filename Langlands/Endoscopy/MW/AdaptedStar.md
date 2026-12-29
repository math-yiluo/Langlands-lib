# Galois actions on a common Levi torus

`Langlands.Endoscopy.MW.AdaptedStarStatement` gives a lattice form of
the compatibility used in the Galois-equivariant passage to standard
parabolic pairs in Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, I.3.1, pp. 52 and 54–55. It concerns the
underlying reductive groups of the pair.

Fix a rational parabolic pair $(P,M)$ of $G$ over a field $F$ and an
`AdaptedPinning` over an extension $K$ of $F$. Thus $T$ is a rational
maximal torus common to $G$ and $M$ which splits over $K$. Its rational
cocharacter defining the pair has dominant scalar extension $\nu$, and
the Levi base is induced by the ambient base. The affine and locally
finite type structure morphisms of $G$ and $M$ are explicit hypotheses.

For each $F$-automorphism of $K$, the star actions defined using the two
pinnings have the same maps on $X^*(T_K)$ and $X_*(T_K)$. The embedding
of Levi roots intertwines the two root permutations. These are the three
conditions in `AdaptedPinning.Matches`. Moreover the ambient star action
fixes $\nu$. The assertion applies to every such choice of pinnings. It
requires no assumption that the chosen chamber is itself Galois stable.
