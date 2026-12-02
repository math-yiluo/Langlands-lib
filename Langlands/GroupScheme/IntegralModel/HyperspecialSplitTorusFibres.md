# Fibrewise maximality of a split torus obtained from a residue-maximal torus

Module `Langlands.GroupScheme.IntegralModel.HyperspecialSplitTorusFibres`, namespace
`Langlands.GroupScheme`.

## Declarations

- `isMaximalTorus_closedPointFibre_of_residue`. Let `R` be a local ring, `T` a commutative group
  scheme and `G` a group scheme over `Spec R`, and `i : T.toGrp ⟶ G` a closed subgroup whose base
  change along `Spec.algebraMap R (IsLocalRing.ResidueField R)` is a maximal torus. Then the base
  change of `i` along `(Spec R).fromSpecResidueField (closedPoint R)` is a maximal torus.

  The image of the point of `Spec (ResidueField R)` is the closed point, because the kernel of the
  residue map is the maximal ideal. Writing the field point as
  `Spec.map (fieldPointResidueMap b) ≫ fromSpecResidueField` (`fieldPointResidueMap_factorization`),
  `isMaximalTorus_baseChange_comp` passes to the iterated base change, and
  `IsMaximalTorus.of_baseChange` reflects maximality along the field extension
  `κ(closedPoint) → ResidueField R`.

- `isFibrewiseMaximalTorus_baseChange_of_residue`. Let `R → A` be a local homomorphism of local
  rings, `G` a reductive group scheme over `R` and `i : T.toGrp ⟶ G` a closed subgroup whose
  pullback to `R/𝔪` is a maximal torus. If `e` is an isomorphism from the base change of `T` to
  `A` with a coordinate split torus `splitTorus (Spec A) I`, then
  `e.inv ≫ (baseChange (Spec.algebraMap R A)).map i` is maximal on every residue-field fibre
  of `Spec A` (`IsFibrewiseMaximalTorus`).

  The closed fibre of `A` maps to the closed point of `R` (`Spec_closedPoint` for the local
  homomorphism), so `isMaximalTorus_fieldPoint_of_residueFibre` and the previous lemma give
  maximality along that field point; `isMaximalTorus_baseChange_comp` moves it to the iterated
  base change and `isMaximalTorus_baseChange_inv_comp_iff` precomposes with `e.inv`. Since the
  torus is split and the base change of `G` is reductive (`IsReductive.baseChange`),
  `localClosedFibreMaximalPropagation` spreads maximality from the closed fibre to all fibres.

These are derived lemmas from Library results; they add no axiom.
