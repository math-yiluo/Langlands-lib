# Lifting the two lists of characters to the upper Levi

In the deformation formula of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.1.5, pp. 194–196, the roots used
for the modifications are restricted to the starting center. Here both
the original list and the one on an induced interval are realized by roots
in a single upper Levi $H$. This is a coordinate construction for the two
lists in `IntervalIntegrals`.

Let $R$ be the relative root system in the fixed real space. For an
invariant cut $S$, `mem_cut_relativeRoots` identifies its relative roots
with
$$
R\cap \mathfrak a_S^\perp.
$$
Indeed the center annihilates every root of the cut. Conversely, a fixed
vector defining the cut belongs to this center, and a root vanishing on
it comes from an absolute root of the cut. Reflection in a root of this
intersection preserves both $R$ and the perpendicular subspace. Thus the
intersection inherits the root system conditions. `upperRow` uses this
fact for $H$.

Each original character in `P.InLevi γ H` comes from a relative root
whose projection to the original center lies in the relative space of
$H$. The center of $H$ lies inside the original center. Pairing the
projection with any vector there gives zero and agrees with pairing the
root itself. The criterion above therefore lifts the character to an
absolute root of $H$.

`intervalRootList` turns such lifts into a list of directions for
`HeightOrbit`. It uses `combine_repr` and `projected` to identify the
vector reconstructed from integral coordinates with the projected root.
`originalRootList` applies this construction at the original center.
`inducedRootList` chooses a preimage of each distinct restriction and
uses `pull_image` to restrict its lift to the center of $L$. This works
even for a zero restriction. Only nonzero directions need to be allowed
characters, as verified by `pull_mem`. The choice of preimages supplies
roots for the weight and does not select or discard any scalar factors in
the coefficient formula.
