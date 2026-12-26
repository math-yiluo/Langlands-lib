import Langlands.Endoscopy.Weighted.FacetRadicalSign
import Langlands.Endoscopy.Weighted.FacetApartmentParabolic
import Langlands.Endoscopy.Weighted.FacetCharacter
import Langlands.Endoscopy.Weighted.FacetWeightImageProof
import Langlands.Endoscopy.Weighted.LocalChamberWall
import Langlands.LinearAlgebra.GMFamilyWallWeights
import Langlands.GroupScheme.Torus.WeightRestriction
import Langlands.GroupScheme.Torus.GeometricRootProfiles
import Langlands.GroupScheme.Reductive.DominantMultipleCoefficients

/-! # The radical determinant forms of adjacent chamber parabolics -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Plancherel Nonstandard GMFamily
open scoped ValuativeRel CategoryTheory.MonObj RealInnerProductSpace

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

variable {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)

attribute [-instance] CategoryTheory.catToReflQuiver

namespace Inherited

local instance radicalForm_affine {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] : IsAffineHom ((BC).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

local instance radicalForm_finiteType {G : GroupScheme (Spec (CommRingCat.of F))}
    [LocallyOfFiniteType G.X.hom] : LocallyOfFiniteType ((BC).obj G).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

omit [Finite k] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem sectionsCoeffEquiv_comp {G H : GroupScheme (Spec (CommRingCat.of K))}
    (z : rationalPoints G) (φ : G ⟶ H) :
    AffineWeil.sectionsCoeffEquiv K H (z ≫ φ.hom.hom) =
      AffineWeil.sectionsCoeffEquiv K G z ≫ φ.hom.hom := by
  apply Over.OverMorphism.ext
  simp only [AffineWeil.sectionsCoeffEquiv_left, Over.comp_left]

omit [Finite k] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Restricting a character along a torus followed by an inner automorphism is restricting it
along the torus. -/
private theorem torusCharacterRestrict_innerIso {H : GroupScheme (Spec (CommRingCat.of K))}
    {T : CommGroupScheme (Spec (CommRingCat.of K))} (s : T.toGrp ⟶ H)
    (n : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ H.X) (χ : rationalCharacters H) :
    torusCharacterRestrict (s ≫ (H.innerIso n).hom) χ = torusCharacterRestrict s χ := by
  change Additive.ofMul ((s ≫ (H.innerIso n).hom) ≫ χ.toMul) = Additive.ofMul (s ≫ χ.toMul)
  rw [Category.assoc, DominantMultiple.innerIso_hom_comp_character]

private theorem adjoint_baseChange {T T' : Scheme.{u}} (f : T' ⟶ T)
    {G Z U : GroupScheme T} {χ : (Gm T).toGrp ⟶ G} {iZ : Z ⟶ G} {iU : U ⟶ G}
    (hZ : (Dynamic.centralizer χ).IsRepresentedBy iZ)
    (hU : (Dynamic.unipotent χ).IsRepresentedBy iU) :
    (Dynamic.centralizerAdjointAction hZ hU).baseChange f =
      Dynamic.centralizerAdjointAction (Dynamic.isRepresentedBy_centralizer_baseChange f χ hZ)
        (Dynamic.isRepresentedBy_unipotent_baseChange f hU) := by
  apply Dynamic.eq_centralizerAdjointAction
  intro X m n
  apply (baseChangePointsEquiv f G X).injective
  rw [baseChangePointsEquiv_comp, AutomorphicAction.baseChangePointsEquiv_act,
    Dynamic.centralizerAdjointAction_act_comp, map_mul, map_mul, map_inv,
    baseChangePointsEquiv_comp, baseChangePointsEquiv_comp]

variable (Y : Inherited t S W v₀ e P) (a : Fin (Y.parabolics.n + 1))

/-! ### The torus of the Levi chart inside the torus of the ambient chart -/

/-- Over the separable closure, the torus of the Levi chart, followed by the inclusion of the
Levi, factors through the torus of the ambient chart. -/
theorem exists_leviTorusFactor :
    ∃ f : Y.M.p.toSplitPinning.torus.toGrp ⟶ Y.C.p.toSplitPinning.torus.toGrp,
      f ≫ Y.C.torusIncl = Y.M.torusIncl ≫ (BC).map Y.i := by
  have : Smooth Y.M.p.toSplitPinning.torus.toGrp.X.hom :=
    Y.M.p.toSplitPinning.isSplitTorus.smooth
  have : Smooth Y.C.p.toSplitPinning.torus.toGrp.X.hom :=
    Y.C.p.toSplitPinning.isSplitTorus.smooth
  refine Y.C.isMaximalSplitTorus_torusIncl.exists_factor_of_rationalPoints
    Y.M.p.toSplitPinning.isSplitTorus _ fun z => ?_
  obtain ⟨c, hc, -⟩ := Y.levi.torus_reverse (AffineWeil.sectionsCoeffEquiv K _ z)
  refine ⟨(AffineWeil.sectionsCoeffEquiv K _).symm c, ?_⟩
  apply (AffineWeil.sectionsCoeffEquiv K ((BC).obj Y.C.G)).injective
  apply (Lie.affineBaseChangeEquiv F K Y.C.G K).injective
  rw [Grp.comp_hom_hom, ← Category.assoc, sectionsCoeffEquiv_comp, sectionsCoeffEquiv_comp,
    sectionsCoeffEquiv_comp, MulEquiv.apply_symm_apply, affineBaseChangeEquiv_comp_baseChange,
    ← Chart.point_eq Y.M, hc, Chart.point_eq Y.C]

/-- A factorization of the Levi chart torus through the ambient chart torus. -/
def leviTorusFactor :
    (CommGroupScheme.baseChange (algebraBaseMap F K)).obj Y.M.p.torus ⟶ Y.C.p.toSplitPinning.torus :=
  Additive.ofMul Y.exists_leviTorusFactor.choose

theorem leviTorusFactor_comp :
    CommGroupScheme.groupHom Y.leviTorusFactor ≫ Y.C.torusIncl = Y.M.torusIncl ≫ (BC).map Y.i :=
  Y.exists_leviTorusFactor.choose_spec

/-- The factorization carries the pinned characters of the ambient chart to those of the Levi
chart. -/
theorem leviTorusFactor_weight (χ : D.X) :
    Y.leviTorusFactor ≫ Y.C.L.weight χ = Y.M.L.weight χ := by
  apply Chart.character_ext Y.M.p.isSplitTorus
  intro z
  obtain ⟨c, hc, hv⟩ := Y.levi.torus_reverse z
  have hz : z ≫ (CommGroupScheme.groupHom Y.leviTorusFactor).hom.hom = c := by
    apply WeightImage.point_injective Y.C
    rw [Chart.point_eq Y.C, Category.assoc, ← Grp.comp_hom_hom, Y.leviTorusFactor_comp,
      Grp.comp_hom_hom, ← Category.assoc, affineBaseChangeEquiv_comp_baseChange,
      ← Chart.point_eq Y.M, hc]
  rw [Lie.characterValue_comp, hz, hv]

/-- The roots of the Levi chart torus on the Lie algebra of the ambient chart group are the
pinned images of the roots of the ambient subsystem. -/
theorem mem_roots_levi (α : characterLattice Y.M.p.toSplitPinning.torus) :
    α ∈ _root_.Langlands.GroupScheme.roots (Y.M.torusIncl ≫ (BC).map Y.i) ↔
      ∃ j ∈ R, Y.M.L.weight (D.datum.root j) = α := by
  have h := mem_roots_comp_iff Y.C.p.isSplitTorus Y.M.p.isSplitTorus Y.leviTorusFactor
    Y.C.torusIncl α
  have key : ∀ {T : CommGroupScheme (Spec (CommRingCat.of K))} {f₁ g₁ : T.toGrp ⟶ (BC).obj Y.C.G}
      (_ : f₁ = g₁) (β : characterLattice T),
      β ∈ _root_.Langlands.GroupScheme.roots f₁ ↔ β ∈ _root_.Langlands.GroupScheme.roots g₁ := by
    rintro T f₁ g₁ rfl β
    rfl
  refine (key Y.leviTorusFactor_comp.symm α).trans (h.trans ?_)
  constructor
  · rintro ⟨-, χ, hχ, rfl⟩
    obtain ⟨j, hj, rfl⟩ := (Chart.mem_roots_torusIncl Y.C χ).mp hχ
    exact ⟨j, hj, (Y.leviTorusFactor_weight _).symm⟩
  · rintro ⟨j, hj, rfl⟩
    have hr := (Chart.mem_roots_torusIncl Y.C _).mpr ⟨j, hj, rfl⟩
    refine ⟨fun h0 => hr.1 ?_, _, hr, Y.leviTorusFactor_weight _⟩
    rw [(map_eq_zero_iff _ Y.M.L.weight.injective).mp h0, map_zero]

/-! ### The chamber cocharacter on the Levi chart torus -/

/-- The chamber cocharacter as a cocharacter of the Levi chart torus. -/
def leviCocharacter : cocharacterLattice Y.M.p.toSplitPinning.torus :=
  (Y.levi.inApartment_lift (Y.chamberCocharacter_inApartment a)).torusCocharacter

theorem groupHom_leviCocharacter :
    CommGroupScheme.groupHom (Y.leviCocharacter a) ≫ Y.M.torusIncl ≫ (BC).map Y.i =
      Dynamic.baseChangeCocharacter (algebraBaseMap F K) (Y.chamberCocharacter a) := by
  rw [← Category.assoc, leviCocharacter,
    ← (Y.levi.inApartment_lift (Y.chamberCocharacter_inApartment a)).baseChangeCocharacter_eq,
    ← Dynamic.baseChangeCocharacter_comp, Chart.Restricts.apartmentLift_comp]

theorem latticePairing_leviCocharacter (χ : D.X) :
    latticePairing _ (Y.M.L.weight χ) (Y.leviCocharacter a) =
      Y.levi.pairing (Y.parabolics.chart a) χ :=
  (Y.levi.inApartment_lift (Y.chamberCocharacter_inApartment a)).latticePairing_torusCocharacter χ

/-- The multiplicity of the pinned image of a root among the weights of the Levi chart torus on
the Lie algebra of the ambient chart group. -/
def rootMultiplicity (j : D.I) : ℕ :=
  Module.finrank K (weightSpace (Y.M.torusIncl ≫ (BC).map Y.i) (Y.M.L.weight (D.datum.root j)))

theorem rootMultiplicity_pos {j : D.I} (hj : j ∈ R) : 0 < Y.rootMultiplicity j := by
  have hr := (Y.mem_roots_levi _).mpr ⟨j, hj, rfl⟩
  exact Nat.pos_of_ne_zero ((mem_roots_iff_finrank_ne_zero _ _).mp hr).2

namespace RadicalModel
variable {Y a}

theorem weight_restrict_det (Z : Y.RadicalModel a) :
    Y.M.L.weight (LeviHeight.restrict Y.M.p Y.M.L Z.det) =
      ∑ᶠ (α : characterLattice Y.M.p.toSplitPinning.torus)
        (_ : 0 < latticePairing _ α (Y.leviCocharacter a)),
        (Module.finrank K (weightSpace (Y.M.torusIncl ≫ (BC).map Y.i) α) : ℤ) • α := by
  let : IsAffine ((BC).obj Y.M.G).X.left := isAffine_of_isAffineHom ((BC).obj Y.M.G).X.hom
  let c := Lie.finiteCoordinates ((BC).obj Z.U)
  have hZ := Y.isRepresentedBy_centralizer a
  have hr := Dynamic.centralizerDeterminantCharacter_restrict
    (Dynamic.isRepresentedBy_centralizer_baseChange (algebraBaseMap F K) _ hZ)
    (Dynamic.isRepresentedBy_unipotent_baseChange (algebraBaseMap F K) Z.rep) c
    Y.M.p.isSplitTorus Y.M.torusIncl _ (Y.groupHom_leviCocharacter a)
  refine Eq.trans ?_ hr
  change Y.M.L.weight (Y.M.L.weight.symm (characterLattice.baseChange (algebraBaseMap F K)
    Y.M.p.torus ((Dynamic.centralizerAdjointAction hZ Z.rep).lieDeterminantCharacter
      (Lie.finiteCoordinates Z.U) Y.M.p.inclusion))) = _
  rw [LinearEquiv.apply_symm_apply,
    AutomorphicAction.lieDeterminantCharacter_baseChange F K _ _ _ c, adjoint_baseChange]
  show _ = torusCharacterRestrict (Y.M.p.toSplitPinning.inclusion ≫
    (((BC).obj Y.M.G).innerIso (GeometricLie.sectionOver K Y.M.g)).hom) _
  rw [torusCharacterRestrict_innerIso]
  rfl

theorem restrict_det_eq_sum (Z : Y.RadicalModel a) :
    LeviHeight.restrict Y.M.p Y.M.L Z.det = ∑ j ∈ (Set.toFinite R).toFinset,
      if 0 < Y.levi.pairing (Y.parabolics.chart a) (D.datum.root j) then
        Y.rootMultiplicity j • D.datum.root j else 0 := by
  classical
  let f : D.I → characterLattice Y.M.p.toSplitPinning.torus :=
    fun j => Y.M.L.weight (D.datum.root j)
  have hf : Function.Injective f := Y.M.L.weight.injective.comp D.datum.root.injective
  apply Y.M.L.weight.injective
  rw [Z.weight_restrict_det, finsum_eq_sum_of_support_subset _
    (s := (Set.toFinite R).toFinset.image f), Finset.sum_image hf.injOn, map_sum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [finsum_eq_if, Y.latticePairing_leviCocharacter, apply_ite Y.M.L.weight, map_zero,
      map_nsmul, natCast_zsmul]
    rfl
  · intro α hα
    change (∑ᶠ _ : 0 < latticePairing _ α (Y.leviCocharacter a),
      (Module.finrank K (weightSpace (Y.M.torusIncl ≫ (BC).map Y.i) α) : ℤ) • α) ≠ 0 at hα
    rw [finsum_eq_if] at hα
    have hr : α ∈ _root_.Langlands.GroupScheme.roots (Y.M.torusIncl ≫ (BC).map Y.i) := by
      rw [mem_roots_iff_finrank_ne_zero]
      exact ⟨fun h => hα (by simp [h]), fun h => hα (by simp [h])⟩
    obtain ⟨j, hj, rfl⟩ := (Y.mem_roots_levi α).mp hr
    exact Finset.mem_image.mpr ⟨j, (Set.Finite.mem_toFinset _).mpr hj, rfl⟩

variable [FiniteDimensional ℝ V]

theorem form_eq_sum (Z : Y.RadicalModel a) (x : t.inside e S) :
    Z.form x = ∑ j ∈ (Set.toFinite R).toFinset,
      if 0 < Y.levi.pairing (Y.parabolics.chart a) (D.datum.root j) then
        (Y.rootMultiplicity j : ℝ) * ⟪t.rootVector e j, x.val⟫ else 0 := by
  change e x.val.val (ratMap D.X (LeviHeight.restrict Y.M.p Y.M.L Z.det)) = _
  rw [Z.restrict_det_eq_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Transport.inner_rootVector]
  split <;> simp [nsmul_eq_mul]

end RadicalModel

variable [FiniteDimensional ℝ V]

/-- A root vector of the ambient subsystem lies in the chamber of the `a`-th rational parabolic
exactly when the root pairs positively with the chamber direction. -/
theorem rootVector_mem_chamberMap_iff {j : D.I} (hj : j ∈ R) :
    t.rootVector e j ∈ (Y.chamberMap a).val ↔
      0 < Y.levi.pairing (Y.parabolics.chart a) (D.datum.root j) := by
  have hd := Transport.inner_flatDirection (t := t) (e := e)
    (Y.levi.pairing_mem_flat Y.realizes e (Y.parabolics.chart a)) j
  show t.rootVector e j ∈ Y.chamberOf (Y.parabolics.chart a) ↔ _
  rw [chamberOf, mem_posSet_iff, hd, Int.cast_pos]
  refine ⟨And.right, fun h => ⟨(t.mem_rootVectors e).mpr ⟨fun h0 => ?_, j, hj, rfl⟩, h⟩⟩
  rw [h0, inner_zero_left] at hd
  exact (Int.cast_pos.mpr h).ne' hd.symm

namespace RadicalModel
variable {Y a}

/-- If the chambers of the rational parabolics `a` and `b` are adjacent along `v`, the radical
determinant form of `b` is strictly smaller on `v` than that of `a`. -/
theorem form_lt {b : Fin (Y.parabolics.n + 1)} {v : t.inside e S}
    (hv : IsAdjacentAlong (t.rootVectors e R) (t.inside e S) (Y.chamberMap a).val
      (Y.chamberMap b).val v) (Z : Y.RadicalModel a) (Z' : Y.RadicalModel b) :
    Z'.form v < Z.form v := by
  rw [Z.form_eq_sum, Z'.form_eq_sum]
  have hs (j : D.I) (hj : j ∈ R) (h : ¬(t.rootVector e j ∈ (Y.chamberMap a).val ↔
      t.rootVector e j ∈ (Y.chamberMap b).val)) :
      (if 0 < Y.levi.pairing (Y.parabolics.chart b) (D.datum.root j) then
        (Y.rootMultiplicity j : ℝ) * ⟪t.rootVector e j, v.val⟫ else 0) <
      (if 0 < Y.levi.pairing (Y.parabolics.chart a) (D.datum.root j) then
        (Y.rootMultiplicity j : ℝ) * ⟪t.rootVector e j, v.val⟫ else 0) := by
    have hm : 0 < (Y.rootMultiplicity j : ℝ) := by exact_mod_cast Y.rootMultiplicity_pos hj
    have ha := Y.rootVector_mem_chamberMap_iff a hj
    have hb := Y.rootVector_mem_chamberMap_iff b hj
    by_cases hp : t.rootVector e j ∈ (Y.chamberMap a).val
    · have hq : t.rootVector e j ∉ (Y.chamberMap b).val := fun hq => h (iff_of_true hp hq)
      rw [ite_eq_left (ha.mp hp), ite_eq_right (mt hb.mpr hq)]
      exact mul_pos hm (ChamberWall.changed_pos (Y.chamberMap a).property hv hp hq)
    · have hq : t.rootVector e j ∈ (Y.chamberMap b).val := by
        by_contra hq
        exact h (iff_of_false hp hq)
      have hn := ChamberWall.changed_pos (Y.chamberMap b).property hv.symm hq hp
      rw [Submodule.coe_neg, inner_neg_right, neg_pos] at hn
      rw [ite_eq_right (mt ha.mpr hp), ite_eq_left (hb.mp hq)]
      exact mul_neg_of_pos_of_neg hm hn
  apply Finset.sum_lt_sum
  · intro j hj
    have hj' := (Set.Finite.mem_toFinset _).mp hj
    by_cases hi : t.rootVector e j ∈ (Y.chamberMap a).val ↔
        t.rootVector e j ∈ (Y.chamberMap b).val
    · have hab := (Y.rootVector_mem_chamberMap_iff b hj').symm.trans
        (hi.symm.trans (Y.rootVector_mem_chamberMap_iff a hj'))
      simp only [hab, le_refl]
    · exact (hs j hj' hi).le
  · suffices ∃ j ∈ R, ¬(t.rootVector e j ∈ (Y.chamberMap a).val ↔
        t.rootVector e j ∈ (Y.chamberMap b).val) by
      obtain ⟨j, hj, hi⟩ := this
      exact ⟨j, (Set.Finite.mem_toFinset _).mpr hj, hs j hj hi⟩
    by_contra! h
    apply adjacentAlong_ne (Y.chamberMap a).property hv
    ext r
    by_cases hr : r ∈ t.rootVectors e R
    · obtain ⟨-, j, hj, rfl⟩ := (t.mem_rootVectors e).mp hr
      exact h j hj
    obtain ⟨x, -, hp⟩ := mem_parabolics_iff.mp (Y.chamberMap a).property
    obtain ⟨y, -, hq⟩ := mem_parabolics_iff.mp (Y.chamberMap b).property
    simp [hp, hq, hr]

end RadicalModel

end Inherited

end Langlands.Endoscopy.Weighted.Facet
