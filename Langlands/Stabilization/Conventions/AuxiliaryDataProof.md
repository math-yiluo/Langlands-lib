# Proof: Arthur's auxiliary data and test functions in the Library's framework

Module `Langlands.Stabilization.Conventions.AuxiliaryDataProof` proves
`Langlands.Stabilization.Conventions.ArthurAuxiliaryStatement` as the theorem
`arthurAuxiliary`, the conjunction of the lemmas `geometricallyInner_refl` and
`moduloCenter_eq_testSpace` below.

## The trivial twist

`geometricallyInner_refl`: base change takes `Iso.refl J` to the identity, and the inner
automorphism of the point `1` is the identity (`innerIso_one_hom` in
`Langlands.GroupScheme.InnerAutomorphismHom`). So the point `1` witnesses
`GeometricallyInner (Iso.refl J)`.

## The support conditions

`exists_isCompact_image_superset`: if `π : X → Y` is an open surjection and `X` is weakly
locally compact, every compact `K ⊆ Y` lies in `π(L)` for a compact `L ⊆ X`. Choose a compact
neighbourhood `N_x` of each `x ∈ X`. The open sets `π(interior N_x)` cover `Y`, so finitely many
cover `K`, and `L` is the union of the corresponding `N_x`. The Library proves the same
statement as `Langlands.Endoscopy.Weighted.Unramified.exists_isCompact_image_superset` in
`Langlands.Endoscopy.Weighted.OrbitalSlicesProof`; it is proved again here so that this module
imports only the point topology it uses.

`moduloCenter_eq_testSpace` uses three facts: `J(F)` is locally compact
(`rationalPoint_locallyCompactSpace` in
`Langlands.AlgebraicGeometry.PointTopology.RationalPointGroups`, using that `J` is locally of
finite type over `F`), the projection `E.project` is continuous (`continuous_rationalPointMap`
in `Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup`), and
`E.project (E.includeCenter c) = 1`, by the field `kernel` of `Auxiliary.Action`. Both spaces
require local constancy and the same equivariance under `C(F)`, so only the support conditions
are compared.

- If the support lies in `C(F) K` with `K` compact, the projected support lies in the compact
  set `E.project(K)`, because `E.project (E.includeCenter c * p) = E.project p`.
- If the projected support lies in a compact `K ⊆ H(F)`, the projection is open and surjective
  (fields `openMap` and `surjective`), so the lemma above gives a compact `L ⊆ J(F)` with
  `K ⊆ E.project(L)`. For `p` in the support choose `q ∈ L` with the same projection. Then
  `q p⁻¹` lies in the kernel, which is the image of `C(F)` (field `kernel`), so
  `q = E.includeCenter c * p` for some `c`, and the support lies in `C(F) L`.

The remaining fields of `Auxiliary.Action` (the lifted conjugation action) are not used.
