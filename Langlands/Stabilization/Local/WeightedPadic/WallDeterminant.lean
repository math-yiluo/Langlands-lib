import Langlands.Stabilization.Local.WeightedPadic.LatticeRetraction
import Langlands.Stabilization.Local.WeightedPadic.SemistandardCompact
import Langlands.GroupScheme.Dynamic.LeviAdjointDeterminantReciprocityReduction
import Langlands.GroupScheme.Dynamic.UnipotentAdjointNilpotent
import Langlands.GroupScheme.Dynamic.UnipotentGradedLie
import Langlands.Representation.Plancherel.RationalCompactLatticePolynomialBoundProof
import Langlands.GroupScheme.Dynamic.SignedParabolicComparison
import Langlands.GroupScheme.Dynamic.LieProof
import Langlands.Endoscopy.LocalHeight

/-! # The opposite radical determinant at a wall -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy
open Langlands.AlgebraicGeometry.PointTopology

universe u

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} (i : S.toGrp ⟶ G)
  (ξ : cocharacterLattice S)
  {M U : GroupScheme (Spec (CommRingCat.of F))} {l : M ⟶ G} {j : U ⟶ G}

namespace WallDeterminant

private theorem adjoint_stable (H : SubgroupFunctor G) (g : rationalPoints G)
    (hg : g ∈ H.carrier (Over.mk (𝟙 _)))
    (x : Additive (lieKernel G F)) (hx : x ∈ RelativeRoot.tangentSubmodule H) :
    adjoint G F (AffineWeil.sectionsCoeffEquiv F G g) x ∈ RelativeRoot.tangentSubmodule H := by
  rw [RelativeRoot.mem_tangentSubmodule, adjoint_val]
  rw [RelativeRoot.mem_tangentSubmodule] at hx
  have hc : Lie.constant G (AffineWeil.sectionsCoeffEquiv F G g) ∈ H.carrier _ :=
    H.comp_mem ((algSpec (CommRingCat.of F)).map
      (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom (CommRingCat.of F) F F)).op)
      (H.comp_mem (ringTestSelfIso F).hom hg)
  exact (H.carrier _).mul_mem ((H.carrier _).mul_mem hc hx) ((H.carrier _).inv_mem hc)

variable [LocallyOfFiniteType G.X.hom] (hS : IsSplitTorus S.toGrp)

include hS in
private theorem tangent_parabolic :
    RelativeRoot.tangentSubmodule (Dynamic.parabolic (CommGroupScheme.groupHom ξ ≫ i)) =
      ⨆ χ : characterLattice S, ⨆ (_ : latticePairing S χ (-ξ) ≤ 0), weightSpace i χ := by
  simp only [map_neg, neg_nonpos]
  rw [← iSup_nat_weightSpace_cocharacter hS ξ i]
  ext X
  exact (dynamicLie F G (CommGroupScheme.groupHom ξ ≫ i) X.toMul).2.1

include hS in
private theorem compl :
    IsCompl (⨆ χ : characterLattice S, ⨆ (_ : 0 < latticePairing S χ (-ξ)), weightSpace i χ)
      (⨆ χ : characterLattice S, ⨆ (_ : latticePairing S χ (-ξ) ≤ 0), weightSpace i χ) := by
  have hi := isInternal_weightSpace_of_isSplitTorus F G S hS i
  refine ⟨hi.submodule_iSupIndep.disjoint_biSup_biSup
    (s := {χ | 0 < latticePairing S χ (-ξ)}) (t := {χ | latticePairing S χ (-ξ) ≤ 0})
    (Set.disjoint_left.mpr fun χ hp hn =>
      not_lt.mpr (show latticePairing S χ (-ξ) ≤ 0 from hn) hp), ?_⟩
  rw [codisjoint_iff, eq_top_iff, ← hi.submodule_iSup_eq_top]
  refine iSup_le fun χ => ?_
  rcases lt_or_ge 0 (latticePairing S χ (-ξ)) with h | h
  · exact le_sup_of_le_left (le_iSup₂_of_le χ h le_rfl)
  · exact le_sup_of_le_right (le_iSup₂_of_le χ h le_rfl)

variable [IsAffineHom U.X.hom]
  (hl : (Dynamic.centralizer (CommGroupScheme.groupHom (-ξ) ≫ i)).IsRepresentedBy l)
  (hj : (Dynamic.unipotent (CommGroupScheme.groupHom (-ξ) ≫ i)).IsRepresentedBy j)

omit [LocallyOfFiniteType G.X.hom] in
private theorem adjoint_incl (m : rationalPoints M) (x : Additive (lieKernel U F)) :
    adjoint G F (AffineWeil.sectionsCoeffEquiv F G (rationalPoints.map l m))
        (Lie.targetMapLinear j F x) =
      Lie.targetMapLinear j F ((Dynamic.centralizerAdjointAction hl hj).differential
        (AffineWeil.sectionsCoeffEquiv F M m) x) := by
  rw [AffineWeil.sectionsCoeffEquiv_target]
  symm
  apply Additive.toMul.injective
  apply Subtype.ext
  let p := AffineWeil.sectionsCoeffEquiv F M m
  change (Dynamic.centralizerAdjointAction hl hj).act (Lie.constant M p) x.toMul.val ≫
      j.hom.hom = (Lie.constant G (p ≫ l.hom.hom)) * (x.toMul.val ≫ j.hom.hom) *
      (Lie.constant G (p ≫ l.hom.hom))⁻¹
  rw [Dynamic.centralizerAdjointAction_act_comp]
  simp only [Lie.constant, Lie.affineMap_apply, Category.assoc]

variable [IsAffine M.X.left] [LocallyOfFiniteType U.X.hom]

/-- The character on the Levi given by its action on the opposite radical. -/
def character : rationalCharacters M :=
  (Dynamic.centralizerAdjointAction hl hj).determinantCharacter (Lie.finiteCoordinates U)

set_option maxRecDepth 4096 in
omit [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom] in
private theorem eval (m : rationalPoints M) :
    rationalCharacterEval (character i ξ hl hj) m = LinearEquiv.det
      ((Dynamic.centralizerAdjointAction hl hj).differential (A := F)
        (AffineWeil.sectionsCoeffEquiv F M m)) := by
  have he : rationalPointEquiv F M.X m = AffineWeil.sectionsCoeffEquiv F M m := by
    apply RingPoint.ext
    rw [rationalPointEquiv_left, AffineWeil.sectionsCoeffEquiv_left]
  rw [← he, Dynamic.GradedCoordinates.rationalPointEquiv_eq_toBase, character,
    Dynamic.GradedCoordinates.rationalCharacterEval_determinantCharacter]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {K : Subgroup (rationalPoints G)}

include hS in
theorem nonpos (hK : HasChamberLieLattice i K)
    (m : rationalPoints M) (u w : rationalPoints G)
    (hu : u ∈ (Dynamic.unipotent (CommGroupScheme.groupHom ξ ≫ i)).carrier (Over.mk (𝟙 _)))
    (hw : w ∈ (Dynamic.unipotent (CommGroupScheme.groupHom (-ξ) ≫ i)).carrier (Over.mk (𝟙 _)))
    (hk : u * rationalPoints.map l m * w ∈ K) :
    (localHeight M m).toAdd (character i ξ hl hj) ≤ 0 := by
  obtain ⟨L, hL, hstable, hs⟩ := hK
  have : Mono j.hom.hom := hj.1
  let t := Lie.targetMapLinear j F
  let W := RelativeRoot.tangentSubmodule (Dynamic.parabolic (CommGroupScheme.groupHom ξ ≫ i))
  let act := Dynamic.centralizerAdjointAction hl hj
  let b := act.differential (A := F) (AffineWeil.sectionsCoeffEquiv F M m)
  let ad := fun g : rationalPoints G => adjoint G F (AffineWeil.sectionsCoeffEquiv F G g)
  have hc : IsCompl (LinearMap.range t) W := by
    rw [show LinearMap.range t = _ from range_targetMapLinear_unipotent hS i (-ξ) hj,
      show W = _ from tangent_parabolic i ξ hS]
    exact compl i ξ hS
  have hsplit : ∀ x ∈ L, ∃ y ∈ L, ∃ z ∈ L, x = y + z ∧
      GenericLie.equiv 𝒪[F] G y ∈ LinearMap.range t ∧ GenericLie.equiv 𝒪[F] G z ∈ W := by
    rw [show LinearMap.range t = _ from range_targetMapLinear_unipotent hS i (-ξ) hj,
      show W = _ from tangent_parabolic i ξ hS]
    exact hs (-ξ)
  have hright (x : Additive (lieKernel U F)) : ad w (t x) ∈ LinearMap.range t := by
    have he : LinearMap.range t =
        RelativeRoot.tangentSubmodule (Dynamic.unipotent (CommGroupScheme.groupHom (-ξ) ≫ i)) := by
      rw [← hj.2, RelativeRoot.tangentSubmodule_range]
    rw [he]
    exact adjoint_stable _ w hw _ (he ▸ LinearMap.mem_range_self t x)
  have hleft (x) (hx : x ∈ W) : ad u x ∈ W :=
    adjoint_stable _ _ (Dynamic.unipotent_le_parabolic _ _ hu) x hx
  have hprod (x) (hx : x ∈ L) : GenericLie.adjoint 𝒪[F] u
      (GenericLie.adjoint 𝒪[F] (rationalPoints.map l m) (GenericLie.adjoint 𝒪[F] w x)) ∈ L := by
    rw [← GenericLie.adjoint_mul, ← GenericLie.adjoint_mul, ← hstable _ hk]
    exact ⟨x, hx, rfl⟩
  have aux := LatticeRetraction.det_of_split (R := 𝒪[F]) (F := F) (E := GenericLie 𝒪[F] G)
    (V := Additive (lieKernel U F)) L
  obtain ⟨r, hr⟩ := aux t (Lie.targetMapLinear_injective j F) W hc hsplit
    (ad u) (ad (rationalPoints.map l m)) (ad w) b.toLinearMap
    (Dynamic.isNilpotent_adjoint_sub_one_of_mem_unipotent _ hu) hleft
    (adjoint_incl i ξ hl hj m) (Dynamic.isNilpotent_adjoint_sub_one_of_mem_unipotent _ hw)
    hright hprod
  rw [← Real.exp_le_one_iff, exp_localHeight, eval, LinearEquiv.coe_det, ← hr]
  have hv : (r : F) ≤ᵥ 1 :=
    (Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation F) _ _).mpr
      (by simpa using (Valuation.mem_integer_iff _ _).mp r.property)
  simpa using! LocalField.residueNormalizedAbsoluteValue_le_of_vle F hv

end WallDeterminant

/-- A wall character with prescribed torus weights and nonpositive height
for the middle factor of a compact product. -/
theorem HasChamberLieLattice.exists_wallCharacter [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {K : Subgroup (rationalPoints G)} (hK : HasChamberLieLattice i K)
    (hS : IsSplitTorus S.toGrp)
    (hl : (Dynamic.centralizer (CommGroupScheme.groupHom ξ ≫ i)).IsRepresentedBy l)
    (s : S.toGrp ⟶ M) (hs : s ≫ l = i) :
    ∃ χ : rationalCharacters M, characterRestrict s χ = positiveWeightCharacter i (-ξ) ∧
      ∀ (m : rationalPoints M) (u w : rationalPoints G),
        u ∈ (Dynamic.unipotent (CommGroupScheme.groupHom ξ ≫ i)).carrier (Over.mk (𝟙 _)) →
        w ∈ (Dynamic.unipotent (CommGroupScheme.groupHom (-ξ) ≫ i)).carrier (Over.mk (𝟙 _)) →
        u * rationalPoints.map l m * w ∈ K → (localHeight M m).toAdd χ ≤ 0 := by
  let ν := CommGroupScheme.groupHom (-ξ) ≫ i
  have hl' : (Dynamic.centralizer ν).IsRepresentedBy l := by
    unfold ν
    rwa [Dynamic.centralizer_groupHom_neg]
  let U := Dynamic.Affine.unipotentScheme ν
  let j : U ⟶ G := Dynamic.Affine.unipotentHom ν
  have hj : (Dynamic.unipotent ν).IsRepresentedBy j := Dynamic.Affine.isRepresentedBy_unipotentHom ν
  have hc : IsClosedSubgroup j := Dynamic.Affine.isClosedSubgroup_unipotentHom ν
  have : IsAffineHom U.X.hom := hc.isAffineHom
  have : LocallyOfFiniteType U.X.hom := hc.locallyOfFiniteType
  exact ⟨WallDeterminant.character i ξ hl' hj,
    characterRestrict_centralizerAdjointDeterminant hS i (-ξ) hl' hj s hs
      (Lie.finiteCoordinates U),
    WallDeterminant.nonpos i ξ hS hl' hj hK⟩

end Langlands.Stabilization.Local.WeightedPadic
