# Canonical cyclic grading from Bruhat representatives

`hasCanonicalGrading_of_bruhat` proves the grading used to compute the cyclic trace in Labesse (1990, Proposition 7′). In addition to the assumptions for `exists_bruhatSupportFiltration`, it uses a continuous generator, representatives carried to one another by the generator, and `B.IsIwasawa` (including integrality of the Levi projection on the Borel intersected with the level).

Let $f$ be the standard spherical vector. The canonical operator fixes $f$ by `IsCanonical.apply_eq_of_fixed`. For a representative $x$, the right translate $g\mapsto f(gx)$ takes value one at $x^{-1}$. `translatedCut` cuts this translate down to $Px^{-1}K$.

For each Weyl label the support condition on the corresponding open initial union and the positivity condition on the radical orbit hold for all sufficiently small open subgroups $K$ by `exists_bruhatCut`. Intersect these finitely many bounds, then intersect their inverse images under all powers of the generator in one period. The resulting single open subgroup is invariant. Since the generator also preserves the Borel, the canonical operator permutes the cuts exactly as it permutes the representatives.

Passing to Jacquet classes preserves this permutation. The support description places each class in its assigned filtration step. Positivity and `principalClass_ne_of_positive` exclude membership in the previous step. `hasPermutedJacquetGrading_of_filtration` now gives the grading by all Weyl labels, allowing an arbitrary open-initial ordering of the orbits.
