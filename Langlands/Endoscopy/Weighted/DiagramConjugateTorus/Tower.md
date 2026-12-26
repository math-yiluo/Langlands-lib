# Realizing the conjugacy over an intermediate field

This module shows that a conjugacy of two closed subgroups over a field
extension \(K\), as produced in [`Descent`](Descent.md), is realized over any
intermediate field \(L\) that contains the conjugator. The proof of
[`DiagramConjugateTorusStatement`](../DiagramConjugateTorus.md) applies it with
\(K=F^{\rm sep}\) and \(L\) the inertia fixed field. The declarations are in the namespace
`Langlands.Endoscopy.Weighted.DiagramConjugateTorus`.

Throughout, \(F\subseteq L\subseteq K\) is a tower of fields (`IsScalarTower F L K`),
\(G\) a group scheme over \(F\), and \(y\) an \(L\)-point of the base change
`baseChanged F L G`. Write \(B_L\) and \(B_K\) for base change from \(F\), and
\(B_{L\to K}\) for base change from \(L\) to \(K\). `towerBaseChangeIso F L K G`
identifies \(B_{L\to K}(B_L G)\) with \(B_K G\).

## Points and inner automorphisms along the tower

- `relativeRationalExtend_eq_sectionOver`: the \(K\)-point
  `relativeRationalExtend F L K G y` of \(B_K G\) is `sectionOver K` of the
  point `GaloisPoint.relativeExtend F L K G` of \(G(K)\) obtained from \(y\).
  The proof uses `coeffEquiv_symm_eq_sectionOver` and
  `baseChangeCoeffEquiv_relativeRationalExtend`.
- `baseChange_innerIso_hom_eq_rationalExtend`: \(B_{L\to K}\) of the inner
  automorphism of \(y\) is the inner automorphism of
  `rationalExtend L K _ y` (`baseChange_innerIso_hom`, with the base point
  rewritten by `rationalExtend_eq_baseChangeBasePoint`).
- `towerBaseChangeIso_comp_innerIso_map` (from `comp_innerIso_hom_comp`) and
  `innerIso_rationalExtend_comp_towerBaseChangeIso` (with
  `towerBaseChangeIso_map_rationalExtend`): the tower isomorphism intertwines
  the inner automorphism of `rationalExtend L K _ y` with that of
  `relativeRationalExtend F L K G y`.
- `baseChange_innerIso_hom_comp_towerBaseChangeIso` and its inverse form
  `baseChange_innerIso_inv_comp_towerBaseChangeIso` combine these:
  \(B_{L\to K}(\operatorname{Int}(y)^{\pm1})\) followed by the tower isomorphism
  equals the tower isomorphism followed by
  \(\operatorname{Int}(\)`relativeRationalExtend F L K G y`\()^{\pm1}\).
- `baseChange_conj_comp_towerBaseChangeIso` adds a homomorphism
  \(t:T\to G\), using the naturality
  `Kottwitz.towerBaseChangeIso_natural` of the tower isomorphism.

The base point is rewritten to `rationalExtend` before the tower isomorphism is
applied, and each step is its own lemma.

## The conjugacy over the intermediate field

Let \(s:S\to G\) and \(t:T\to G\) be closed subgroups of commutative group
schemes, and \(c:B_K S\cong B_K T\) with
`GeometricLie.ConjugatesTori K s t g c` for
\(g=\)`relativeExtend F L K G (baseChangeCoeffEquiv F L G y)`.

- `CommGroupScheme.toGrpIso` is the isomorphism of underlying group schemes of an
  isomorphism of commutative group schemes.
- `conjugatesTori_relativeRationalExtend` and
  `baseChange_map_eq_of_conjugatesTori` restate the hypothesis: \(B_K(s)\) is
  `CommGroupScheme.toGrpIso c` followed by \(B_K(t)\) and the inverse of the inner
  automorphism of `relativeRationalExtend F L K G y`.
- `range_towerBaseChange_eq_of_conjugatesTori`: \(B_{L\to K}(B_L s)\) and
  \(B_{L\to K}\) of \(B_L(t)\) followed by \(\operatorname{Int}(y)^{-1}\) have the
  same image subfunctor. Composing with the tower isomorphism does not change
  this (`SubgroupFunctor.range_comp_iso_eq_iff`). After the naturality of the
  tower isomorphism and `baseChange_conj_comp_towerBaseChangeIso`, both sides
  are \(B_K\) of the restated hypothesis, up to isomorphisms of the source
  (`SubgroupFunctor.range_iso_comp`).
- `range_baseChange_eq_of_conjugatesTori`: the same equality holds over \(L\).
  Both maps are closed subgroups (`IsClosedSubgroup.baseChange`,
  `IsClosedSubgroup.comp_iso`). `fieldExtension_fpqc` makes \(L\to K\) fpqc, so
  `SubgroupFunctor.range_eq_of_baseChange_eq` with
  `SubgroupFunctor.range_baseChangeHom` descends the equality.
- `exists_iso_conj_of_tower`: `IsClosedSubgroup.sourceIsoOfRangeEq` gives
  \(c_L:B_L S\cong B_L T\) such that \(c_L\) followed by \(B_L(t)\) and the
  inner automorphism of \(y^{-1}\) is \(B_L(s)\). Here `innerIso_inv_hom`
  identifies the inner automorphism of \(y^{-1}\) with the inverse of that of
  \(y\).
