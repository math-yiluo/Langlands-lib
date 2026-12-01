# The Poincaré tensor on arbitrary covers: uniqueness and existence

Keep the setting of `PoincareTensorClass`: \(R\) is a local Artinian
\(\mathbb Q\)-algebra, \(A\) is an abelian scheme over \(R\), and \(A^\vee\) is
its dual (`dualAbelianSchemeFromEvaluation`). The product
\(P=A\times_R A^\vee\) carries the Poincaré bundle \(\mathcal P\)
(`poincareOnProduct`). Here \(U\) and \(V\) are now arbitrary finite affine
covers of \(A\) and \(A^\vee\), \(W\) is their product cover, and \(\kappa\)
is the cross cup product `crossCupH1`.

- `poincareTensor_unique`: at most one tensor \(t\) satisfies
  `RefinesToFirstChern` for \(\kappa(t)\), that is, \(\kappa(t)\) refines on
  some finite trivializing refinement of \(W\) to the first Chern class of
  \(\mathcal P\). This is `crossCupH1_firstChern_unique` (`CrossCupInjective`)
  for the abelian scheme and its dual.
- `exists_poincareTensor`: such a tensor exists. The covers \(U\) and \(V\)
  refine the doubled covers `inversionCover`, on which inversion acts through
  the involution `swapChart`. There the tensor is given by
  `exists_crossCupH1_poincareFirstChernClass`. Refining it to \(U\) and
  \(V\) preserves the property (`RefinesToFirstChern.refine`,
  `refinementH2_crossCupH1`); the frame comes from
  `exists_abelianProductFrame`.
