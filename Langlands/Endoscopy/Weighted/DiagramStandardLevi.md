# The rational Levi of a fixed dominant cocharacter

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.2,
pp. 149–150, passes from the standard dual Levi in (1) to the
corresponding standard Levi over $F$. `DiagramStandardLeviStatement`
formulates the group construction for the dominant cocharacter on
the original side of `DiagramDominantLeviStatement`.

Let $K$ be an algebraic closure of a field $F$ of characteristic zero.
The group in `p` has a maximal torus $T$ over $F$ and a pinning over
$K$. `RationalChamber` means that the ordinary Galois action on the
absolute root datum equals the star action. This requires the chamber
to be preserved and imposes no descent condition on the root vectors.
Suppose $\nu\in X_*(T_K)$ is dominant and fixed by the star action.

The conclusion asks for a `DiagramStandardFace` with a cocharacter
of $T$ over $F$ lifting to $\nu$. The inclusion of the resulting
group represents the centralizer of this cocharacter and also the
centralizer of a split subtorus over $F$. The case $\nu=0$ is included.
The full maximal torus is retained. The isomorphism on cocharacters
is induced by the group inclusion, as tested after base change, and
the character isomorphism in the opposite direction is its dual.
The roots correspond bijectively to those pairing to zero with $\nu$,
with their coroots and the inherited simple roots. The chamber of the
Levi is rational and the character identification intertwines star
actions. These conclusions describe the full Levi even when its
derived subgroup has smaller rank.
