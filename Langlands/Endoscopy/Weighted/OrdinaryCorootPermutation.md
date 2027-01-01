# Rigidity of conjugations preserving the positive coroots

For a split pinning $p$ and a rational point $g$, `CorootPermutation p g`
records a permutation $e$ preserving positivity such that
$$g\,\alpha_i^\vee(t)\,g^{-1}=\alpha_{e(i)}^\vee(t)$$
for every root index $i$ and every field unit $t$. This criterion uses only
coroot points and the signs of roots. It applies to the discrepancy between
a comparison of pinnings and its Galois translate.

Over an algebraically closed field the module proves three consequences.

* `toral` shows that $g$ is in the image of the pinned torus. Reflection
  induction identifies positivity in the base with positivity in the dual
  base. Hence the permutation preserves the index set for the sum of the
  positive coroots. Evaluation takes addition of cocharacters to multiplication
  of torus points, so conjugation fixes this sum on all units. Density of
  rational points promotes the identity to one of morphisms out of the
  multiplicative group. The sum pairs with each root to twice its nonzero
  height, so the generic cocharacter centralizer theorem identifies its
  centralizer with the pinned torus.
* `fixed` shows $e(i)=i$ for every index. Torus points commute with one
  another. Cancellation of the torus inclusion and rational point density
  identify each pair of cocharacters, and the coroot map is injective.
* `central` assumes in addition that conjugation fixes some nonidentity
  point in each positive simple root subgroup. Using a linked root
  parametrization, each such point has a nonzero parameter. Conjugation
  scales it by the corresponding root character, forcing the character to
  equal one. The simple root kernel criterion from
  `DerivedCoverRootEquivarianceProof` then puts $g$ in the center, hence in
  the center of the group of rational points.
