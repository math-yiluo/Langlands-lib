# The radical determinant forms of adjacent chamber parabolics

Module `Langlands.Endoscopy.Weighted.FacetRadicalForm`.

Fix inherited data `Y` (`Facet.Inherited`), with ambient tame chart `Y.C`, Levi chart `Y.M` and
Levi inclusion `Y.i : Y.M.G ⟶ Y.C.G`, and write `K` for the separable closure of `F` and `BC` for
base change from `F` to `K`. For a rational parabolic `P_a = Y.parabolics.chart a` and a model
`Z : Y.RadicalModel a` of its unipotent radical `N_a`, the module
`Langlands.Endoscopy.Weighted.FacetRadicalSign` defines the character `Z.det` of `M` on the top
exterior power of `Lie N_a` and the linear form `Z.form : t.inside e S →ₗ[ℝ] ℝ`, the pairing with
the restriction `LeviHeight.restrict Y.M.p Y.M.L Z.det ∈ D.X` of that character to the pinned
torus of `Y.M`.

This module computes that restriction as a sum over the roots of the ambient subsystem `R` and
deduces the strict inequality across walls, `form_lt`: if the chambers of `P_a` and `P_b` are
adjacent along the normal `v` (`IsAdjacentAlong`), then `Z'.form v < Z.form v` for all models `Z` of `N_a` and `Z'` of `N_b`. This is
the hypothesis `Inherited.FormLtAcrossWalls Y` of
`Langlands.Endoscopy.Weighted.FacetChamberPositivity`.

The mathematics is the classical description of the modulus character: the character of a Levi
`M` on `det Lie N_P` restricts to a maximal torus of `M` as the sum of the roots occurring in
`Lie N_P`, counted with the dimensions of their root spaces; these are the roots that pair
positively with a cocharacter defining `P` (Borel, *Linear algebraic groups*, 2nd ed., IV.14.18,
pp. 197–198, describes the radical root spaces). Arthur, *An introduction to the trace formula*,
Clay Math. Proc. 4 (2005), defines positive orthogonal sets in §17, p. 94, and states the
positivity of `{−H_P(x_v)}` in §18, p. 102, without giving this computation; here the
determinant calculation supplies the wall comparison used to prove that positivity. Crossing a wall changes the
sign of exactly the roots that separate the two chambers, and each such root contributes a term
whose value on the normal is strictly smaller for one of the two parabolics. The proofs follow
those for `LocalLevi` in `Langlands.Endoscopy.Weighted.LocalRadicalCharacter`
(`RadicalModel.restrict_det`) and `Langlands.Endoscopy.Weighted.LocalHeightPositivity`
(`RadicalModel.form_eq_sum`, `RadicalModel.form_lt`).

All declarations are in the namespace `Langlands.Endoscopy.Weighted.Facet.Inherited`.

## The Levi chart torus inside the ambient chart torus

- `exists_leviTorusFactor Y`: there is a morphism
  `f : Y.M.p.toSplitPinning.torus.toGrp ⟶ Y.C.p.toSplitPinning.torus.toGrp` with
  `f ≫ Y.C.torusIncl = Y.M.torusIncl ≫ BC.map Y.i`. The embedded chart torus of `Y.C` is a
  maximal split torus (`Chart.isMaximalSplitTorus_torusIncl`), so by
  `IsMaximalSplitTorus.exists_factor_of_rationalPoints` it suffices that every `K`-point of the
  Levi chart torus maps into it; this is `Y.levi.torus_reverse`, read through
  `AffineWeil.sectionsCoeffEquiv`, `Chart.point_eq` and
  `affineBaseChangeEquiv_comp_baseChange`.
- `leviTorusFactor Y` (definition): a chosen such factorization, written as a morphism of
  commutative group schemes from the base change of `Y.M.p.torus`; `leviTorusFactor_comp` is the
  factorization identity.
- `leviTorusFactor_weight Y χ`: `Y.leviTorusFactor ≫ Y.C.L.weight χ = Y.M.L.weight χ` for
  `χ : D.X`, so the factorization carries the pinned characters of `Y.C` to those of `Y.M`. Both
  sides are characters of a split torus, so they agree once they agree on `K`-points
  (`Chart.character_ext`); on a point `z` both values are computed by `Y.levi.torus_reverse`,
  after identifying the image of `z` through `WeightImage.point_injective`.
- `mem_roots_levi Y α`: a character `α` of the Levi chart torus is a root of
  `Y.M.torusIncl ≫ BC.map Y.i` (the Levi chart torus acting on the Lie algebra of the base
  change of `Y.C.G`) iff `α = Y.M.L.weight (D.datum.root j)` for some `j ∈ R`. Through the
  factorization, `mem_roots_comp_iff` reduces the roots to the nonzero restrictions of the roots
  of `Y.C.torusIncl`, which are `Y.C.L.weight (D.datum.root j)` for `j ∈ R`
  (`Chart.mem_roots_torusIncl`); `leviTorusFactor_weight` gives the restrictions, and they are
  nonzero because the roots of `Y.C.torusIncl` are.

## The chamber cocharacter and root multiplicities

- `leviCocharacter Y a` (definition): the cocharacter of the Levi chart torus obtained from the
  chamber cocharacter `Y.chamberCocharacter a` by `Y.levi.inApartment_lift` and
  `InApartment.torusCocharacter`.
- `groupHom_leviCocharacter Y a`: followed by `Y.M.torusIncl ≫ BC.map Y.i`, it is the base change
  of the chamber cocharacter (`InApartment.baseChangeCocharacter_eq`,
  `Dynamic.baseChangeCocharacter_comp`, `Chart.Restricts.apartmentLift_comp`).
- `latticePairing_leviCocharacter Y a χ`: the pairing of `Y.M.L.weight χ` with it is
  `Y.levi.pairing P_a χ` (`InApartment.latticePairing_torusCocharacter`).
- `rootMultiplicity Y j` (definition): the dimension over `K` of the weight space of
  `Y.M.L.weight (D.datum.root j)` for `Y.M.torusIncl ≫ BC.map Y.i`; `rootMultiplicity_pos`: it is
  positive for `j ∈ R` (`mem_roots_levi`, `mem_roots_iff_finrank_ne_zero`).

## The determinant as a sum of roots (namespace `Inherited.RadicalModel`)

- `weight_restrict_det Z`: `Y.M.L.weight (LeviHeight.restrict Y.M.p Y.M.L Z.det)` is the finite
  sum, over the characters `α` of the Levi chart torus pairing positively with
  `leviCocharacter Y a`, of `dim_K (weight space of α) • α`. This is
  `Dynamic.centralizerDeterminantCharacter_restrict` for the base change to `K` of the
  centralizer and unipotent subgroups of the chamber cocharacter
  (`Dynamic.isRepresentedBy_centralizer_baseChange`,
  `Dynamic.isRepresentedBy_unipotent_baseChange`), with the torus `Y.M.torusIncl` and the
  cocharacter `leviCocharacter Y a`. The left side is rewritten by
  `AutomorphicAction.lieDeterminantCharacter_baseChange` and the compatibility of the adjoint
  action of the centralizer with base change (a private lemma of the module, as in
  `LocalRadicalCharacter`); the conjugation by `GeometricLie.sectionOver K Y.M.g` in
  `Y.M.torusIncl` does not change the restriction of a character
  (`DominantMultiple.innerIso_hom_comp_character`).
- `restrict_det_eq_sum Z`: `LeviHeight.restrict Y.M.p Y.M.L Z.det` is the sum over `j ∈ R` of
  `rootMultiplicity Y j • D.datum.root j` over those `j` with
  `0 < Y.levi.pairing P_a (D.datum.root j)`. The support of the sum in `weight_restrict_det` lies
  among the roots of `Y.M.torusIncl ≫ BC.map Y.i`, which `mem_roots_levi` lists injectively by
  `R`; then `latticePairing_leviCocharacter` identifies the positivity condition.
- `form_eq_sum Z x`: hence
  `Z.form x = ∑_{j ∈ R} (if 0 < Y.levi.pairing P_a (D.datum.root j) then
  rootMultiplicity Y j * ⟪t.rootVector e j, x⟫ else 0)` (`Transport.inner_rootVector`).

## Chambers and the comparison across a wall

- `rootVector_mem_chamberMap_iff Y a hj`: for `j ∈ R`, the root vector `t.rootVector e j` lies in
  the chamber `(Y.chamberMap a).val` iff `0 < Y.levi.pairing P_a (D.datum.root j)`. The chamber
  is the set of nonzero root vectors of `R` positive on the flat direction of
  `Y.levi.pairing P_a` (`chamberOf`, `mem_posSet_iff`), and `Transport.inner_flatDirection`
  evaluates the inner product; a positive value also shows that the root vector is nonzero.
- `RadicalModel.form_lt hv Z Z'`, for `hv : IsAdjacentAlong (t.rootVectors e R) (t.inside e S)
  (Y.chamberMap a).val (Y.chamberMap b).val v`: `Z'.form v < Z.form v`. Write both forms by
  `form_eq_sum` and compare termwise. If the root vector of `j ∈ R` lies in both chambers or in
  neither, the terms agree by `rootVector_mem_chamberMap_iff`. If it lies only in the chamber of
  `P_a`, its inner product with `v` is positive (`ChamberWall.changed_pos`), so the `a`-term is
  positive and the `b`-term is `0`. If it lies only in the chamber of `P_b`, the same lemma for
  the reversed adjacency along `−v` makes the inner product negative, so the `b`-term is
  negative and the `a`-term is `0`. Root multiplicities are positive (`rootMultiplicity_pos`).
  Some root vector lies in exactly one of the chambers: otherwise the two chambers, which consist
  of root vectors of `R` (`mem_parabolics_iff`, `mem_posSet_iff`), would be equal, contradicting
  `adjacentAlong_ne`. `Finset.sum_lt_sum` concludes.

The module has no `sorry` and no new axioms.
