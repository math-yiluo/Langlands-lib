import Langlands.BaseChange.Unitary.SimpleRootBallCell
import Langlands.GroupScheme.IntegralModel.SplitRootReduction
import Langlands.GroupScheme.IntegralModel.SplitIntegralPoints
import Langlands.GroupScheme.Rational.RootSubgroupBaseChange
import Langlands.BruhatTits.Unipotent.CocharacterContraction
import Langlands.LocalField.RingEquivTransport

/-! # Evaluation of contracting orbits at a uniformizer -/
noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.Geometry.Building Langlands.LocalGalois.Separable
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary.PrincipalSeries.SimpleRootBall

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

variable {k G : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} (D : RationalRootModel M R)

open RelativeRoot

open Langlands.AlgebraicGeometry.PointTopology

private local instance : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
private local instance : Smooth M.model.group.X.hom := M.model_reductive.smooth

open IntegralModel IntegralModel.DynamicModels

set_option quotPrecheck false in
local notation "bK" => Spec.algebraMap ↥𝒪[k] k

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open ValuativeRel
private theorem pi_lt_one : valuation k (D.uniformizer : k) < 1 := by
  apply (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt k).strictMono.lt_iff_lt.mp
  change FML.normalizedMultiplicativeValuation k (D.uniformizer : k) < _
  have hp : FML.normalizedMultiplicativeValuation k (D.uniformizer : k) =
      WithZero.exp (-1) := D.ord_uniformizer
  rw [hp, map_one, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  decide

private theorem exists_coordinate :
    ∃ r : Γ(Spec (CommRingCat.of ↥𝒪[k]), ⊤),
      (residueBaseMap ↥𝒪[k]).appTop r = 0 ∧
      (Spec.algebraMap ↥𝒪[k] k).appTop r = (Gm.pointsEquiv _ _ (piPoint D)).val := by
  have h := pi_lt_one D
  let p : 𝒪[k] := ⟨_, h.le⟩
  have hz : IsLocalRing.residue ↥𝒪[k] p = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal]
    exact fun hu => h.ne ((Valuation.integer.integers (valuation k)).isUnit_iff_valuation_eq_one.mp hu)
  refine ⟨(Scheme.ΓSpecIso (CommRingCat.of ↥𝒪[k])).inv p, ?_, ?_⟩
  · apply (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.injective
    rw [map_zero]
    change ((Spec.map (CommRingCat.ofHom (IsLocalRing.residue ↥𝒪[k]))).appTop ≫
      (Scheme.ΓSpecIso _).hom) _ = _
    rw [Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply, Iso.inv_hom_id_apply]
    exact hz
  · apply (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.injective
    change ((Spec.map (CommRingCat.ofHom (algebraMap ↥𝒪[k] k))).appTop ≫
      (Scheme.ΓSpecIso _).hom) _ = (Gm.affinePointsEquiv _ (piPoint D)).val
    rw [Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply, Iso.inv_hom_id_apply,
      piPoint, MulEquiv.apply_symm_apply]
    rfl

set_option quotPrecheck false in
local notation "Oₛ" => Spec (CommRingCat.of ↥𝒪[k])
set_option quotPrecheck false in
local notation "Fₛ" => Spec (CommRingCat.of k)

private abbrev restrictBase {X Y : Scheme.{u}} (b : Y ⟶ X) :
    (Over.map b).obj (Over.mk (𝟙 Y)) ⟶ Over.mk (𝟙 X) := Over.homMk b (by simp)

private theorem orbit_value (x : M.model.integralSections)
    (e : Over.mk (𝟙 Oₛ) ⊗ AffineLine.scheme Oₛ ⟶ M.model.group.X)
    (h0 : Dynamic.evalZero e = 1) :
    ∃ y ∈ M.model.congruenceSubgroup,
      ∀ (V : Over Fₛ) (f : V ⟶ Over.mk (𝟙 Fₛ)) (s : V ⟶ M.model.genericFibre.X),
        let t := (Over.map bK).map f ≫ restrictBase bK
        let z := baseChangePointsEquiv bK M.model.group V s
        ∀ w : (Over.map bK).obj V ⟶ (Gm Oₛ).X,
          Gm.pointsEquiv _ _ w = Gm.pointsEquiv _ _ (f ≫ piPoint D) →
          CartesianMonoidalCategory.lift t (w ≫ AffineLine.unitInclusion Oₛ) ≫ e = z * (t ≫ x) * z⁻¹ →
          f ≫ y = (s ≫ M.model.genericIso.hom.hom.hom) * (f ≫ M.model.integralPointMap x) *
            (s ≫ M.model.genericIso.hom.hom.hom)⁻¹ := by
  obtain ⟨r, hr0, hr⟩ := exists_coordinate D
  let a := (AffineLine.homEquiv (Over.mk (𝟙 Oₛ))).symm r
  let u := CartesianMonoidalCategory.lift (𝟙 _) a ≫ e
  refine ⟨M.model.integralPointMap u, (M.model.mem_congruenceSubgroup _).mpr ⟨u, ?_, rfl⟩, ?_⟩
  · let b := residueBaseMap ↥𝒪[k]
    have he : restrictBase b ≫ a = restrictBase b ≫ toUnit _ ≫ AffineLine.zeroSection Oₛ := by
      apply (AffineLine.homEquiv _).injective
      rw [← Category.assoc, AffineLine.homEquiv_comp_zeroSection, AffineLine.homEquiv_comp,
        show AffineLine.homEquiv _ a = r from Equiv.apply_symm_apply _ _]
      exact hr0
    apply (baseChangePointsEquiv b M.model.group (Over.mk (𝟙 _))).injective
    rw [reduction, baseChangePointsEquiv_baseChangeSectionHom, map_one]
    change restrictBase b ≫ u = 1
    have H := congrArg (fun q => restrictBase b ≫ q) h0
    dsimp only [Dynamic.evalZero] at H
    rw [← Category.assoc, comp_lift, Category.comp_id, MonObj.comp_one] at H
    unfold u
    rw [← Category.assoc, comp_lift, Category.comp_id, he, H]
  intro V f s t z w hw h
  have he : t ≫ a = w ≫ AffineLine.unitInclusion Oₛ := by
    apply (AffineLine.homEquiv _).injective
    rw [AffineLine.homEquiv_comp_unitInclusion, hw, Gm.pointsEquiv_naturality,
      show t = (Over.map bK).map f ≫ restrictBase bK from rfl, Category.assoc, AffineLine.homEquiv_comp, AffineLine.homEquiv_comp,
      show AffineLine.homEquiv _ a = r from Equiv.apply_symm_apply _ _]
    exact congrArg (fun v => f.left.appTop v) hr
  have hy : f ≫ baseChangeSectionHom bK M.model.group u =
      s * (f ≫ baseChangeSectionHom bK M.model.group x) * s⁻¹ := by
    apply (baseChangePointsEquiv bK M.model.group V).injective
    rw [map_mul, map_mul, map_inv, baseChangePointsEquiv_naturality,
      baseChangePointsEquiv_naturality, baseChangePointsEquiv_baseChangeSectionHom,
      baseChangePointsEquiv_baseChangeSectionHom, ← Category.assoc, ← Category.assoc]
    change t ≫ u = z * (t ≫ x) * z⁻¹
    unfold u
    rw [← Category.assoc, comp_lift, Category.comp_id, he, h]
  change f ≫ baseChangeSectionHom bK M.model.group u ≫ M.model.genericIso.hom.hom.hom =
    _ * (f ≫ baseChangeSectionHom bK M.model.group x ≫ M.model.genericIso.hom.hom.hom) * _
  rw [← Category.assoc, hy, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc]

namespace Extension

variable {D} (E : Extension D)

include E in
theorem integralScaling : IntegralScaling D (levelOne M) := by
  intro a ha x hx hxk
  obtain ⟨z, rfl⟩ := (mem_level M x).mp hxk
  have ha' : E.char a ≠ 0 := (map_ne_zero_iff E.char E.char.injective).mpr ha
  have hz : z ∈ (subgroup E.j (E.char a)).carrier _ := by
    have hx' : M.model.integralPointMap z ∈ (subgroup E.generic (E.genChar a)).carrier _ := by
      rw [E.subgroup_eq]
      exact hx
    obtain ⟨v, h⟩ := SplitRoot.exists_integral_section_of_generic_mem M.model E.split E.j
      (E.char a) ha' z hx'
    rw [← (SplitRoot.integral_properties M.model E.split E.j (E.char a) ha').1.2]
    exact ⟨v, h⟩
  obtain ⟨e, he, he0⟩ := hz
  obtain ⟨y, hy, hv⟩ := orbit_value D z e he0
  refine ⟨y, ?_, (mem_one M _).mpr hy⟩
  intro V f s hs
  let s' := s ≫ (CommGroupScheme.groupHom E.e.inv).hom.hom
  let u := baseChangePointsEquiv bK E.S.toGrp V s'
  have hs' : s' ≫ (CommGroupScheme.groupHom (E.genChar a)).hom.hom = f ≫ piPoint D := by
    rw [hs]
    change (s ≫ _) ≫ _ = _
    rw [Category.assoc]
    change s ≫ (CommGroupScheme.groupHom (characterLattice.congr E.e (E.genChar a))).hom.hom = _
    rw [E.congr_char]
  have h := hv V f (s' ≫ ((GroupScheme.baseChange bK).map E.j).hom.hom)
    (u ≫ (CommGroupScheme.groupHom (E.char a)).hom.hom) (by
      rw [← hs']
      exact (characterValue_baseChange bK (E.char a) V s').symm) (by
      rw [baseChangePointsEquiv_comp, Category.assoc u, ← lift_whiskerLeft_assoc, he, lift_orbit,
        AutomorphicAction.conjugation_act])
  have hj : (s' ≫ ((GroupScheme.baseChange bK).map E.j).hom.hom) ≫
      M.model.genericIso.hom.hom.hom = s ≫ D.splitInclusion.hom.hom := by
    rw [Category.assoc]
    change s' ≫ (M.model.genericHom E.j).hom.hom = _
    rw [E.comm]
    change (s ≫ _) ≫ _ = _
    rw [Category.assoc]
    change s ≫ (CommGroupScheme.groupHom (E.e.inv ≫ E.e.hom) ≫ D.splitInclusion).hom.hom = _
    rw [Iso.inv_hom_id]
    change s ≫ (𝟙 _ ≫ D.splitInclusion).hom.hom = _
    rw [Category.id_comp]
  rw [hj] at h
  exact h

private local instance : IsAffine M.model.group.X.left := isAffine_of_isAffineHom M.model.group.X.hom

include E in
theorem contract (ν : cocharacterLattice D.split) (x : rationalPoints M.group)
    (hx : x ∈ contracting D ν) (hk : x ∈ M.model.integralPoints) :
    (torusAt D ν : G) * M.points x * (torusAt D ν : G)⁻¹ ∈ levelOne M := by
  have hm : x ∈ (unipotentModel M.model (E.action ν)).integralPoints.map
      (rationalPoints.map (M.model.genericHom (Dynamic.Affine.unipotentHom (E.action ν)))) := by
    rw [unipotent_map_integralPoints_eq, ← (unipotent_isRepresentedBy_genericHom M.model
      (E.action ν)).2, (E.unipotent_rep ν).2]
    exact ⟨hk, hx⟩
  obtain ⟨_, ⟨v, rfl⟩, rfl⟩ := hm
  rw [← (unipotentInclusion M.model (E.action ν)).integralPointMap_naturality]
  let z := rationalPoints.map (Dynamic.Affine.unipotentHom (E.action ν)) v
  have hz : z ∈ (Dynamic.unipotent (E.action ν)).carrier _ := by
    rw [← (Dynamic.Affine.isRepresentedBy_unipotentHom (E.action ν)).2]
    exact ⟨v, rfl⟩
  obtain ⟨e, he, he0⟩ := hz
  obtain ⟨y, hy, hv⟩ := orbit_value D z e he0
  let u := piPoint D ≫ (Gm.baseChangeIso bK).inv.hom.hom
  have h := hv _ (𝟙 _) (piPoint D ≫ (Dynamic.baseChangeCocharacter bK (E.action ν)).hom.hom)
    (baseChangePointsEquiv bK (Gm Oₛ).toGrp _ u) (by
      rw [Category.id_comp]
      exact Gm.baseChangeUnitsEquiv_baseChangeIso_inv bK _ (piPoint D)) (by
      rw [Dynamic.baseChangePointsEquiv_baseChangeCocharacter, ← lift_whiskerLeft_assoc, he]
      simp only [Dynamic.orbit, MonObj.comp_mul, GrpObj.comp_inv, lift_snd_assoc, lift_fst_assoc]
      rfl)
  rw [Category.id_comp, Category.id_comp, Category.assoc, ← Grp.comp_hom_hom,
    E.action_generic] at h
  rw [torusAt_val, ← map_inv, ← map_mul, ← map_mul, mem_one]
  rw [h] at hy
  exact hy

end Extension

open BruhatTits.DynamicUnipotentContainment Filter _root_.Topology

variable (ν : cocharacterLattice D.split) (hν : IsGenericCocharacter D.splitInclusion ν)
  (hP : (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ D.splitInclusion)).IsRepresentedBy
      M.borelMap) {D} (E : Extension D)

private theorem torusAt_cochar :
    (torusAt D ν : G) = M.points (cocharPoint (CommGroupScheme.groupHom ν ≫ D.splitInclusion)
      D.uniformizer) := by
  rw [torusAt_val, cocharPoint_eq, Grp.comp_hom_hom, ← Category.assoc]

include hP hν E in
theorem Extension.contract_opposite (v : G) (hv : v ∈ B.opposite) (hk : v ∈ B.level.subgroup) :
    (torusAt D ν : G)⁻¹ * v * (torusAt D ν : G) ∈ B.opposite ∧
    (torusAt D ν : G)⁻¹ * v * (torusAt D ν : G) ∈ B.level.subgroup := by
  rw [← negative_map D ν hν hP] at hv ⊢
  obtain ⟨x, hx, rfl⟩ := hv
  have ht : (torusAt D (-ν) : G) = (torusAt D ν : G)⁻¹ := by
    rw [torusAt_val, torusAt_val, ← map_inv]
    unfold atPoint
    rw [← neg_one_zsmul, comp_groupHom_zsmul, zpow_neg_one, GrpObj.inv_comp]
  have he : (torusAt D ν : G)⁻¹ * M.points x * (torusAt D ν : G) =
      (torusAt D (-ν) : G) * M.points x * (torusAt D (-ν) : G)⁻¹ := by rw [ht, inv_inv]
  change _ * M.points x * _ ∈ _ ∧ _ * M.points x * _ ∈ _
  rw [he]
  refine ⟨?_, levelOne_le M (E.contract (-ν) x hx ((mem_level M x).mp hk))⟩
  rw [torusAt_cochar, ← map_inv, ← map_mul, ← map_mul]
  exact ⟨_, Dynamic.conj_mem_unipotent _ (Dynamic.centralizer_le_parabolic _ _
    (cocharPoint_mem_centralizer _ _)) hx, rfl⟩

variable (n : B.WeylRepresentative) (C : B.intertwiningRadical n ≃ₜ* B.intertwiningRadical n)
  (hC : ∀ x : B.intertwiningRadical n, (C x : G) = (torusAt D ν : G) * x * (torusAt D ν : G)⁻¹)

include E hC hP in
theorem Extension.contract_step (x : B.intertwiningRadical n) (hk : (x : G) ∈ B.level.subgroup) :
    (C x : G) ∈ levelOne M := by
  have hx : (x : G) ∈ B.borel.U := x.property.1
  rw [← positive_map D ν hP] at hx
  obtain ⟨v, hv, he⟩ := hx
  rw [hC, ← he]
  rw [← he] at hk
  exact E.contract ν v hv ((mem_level M v).mp hk)

include hC hP in
theorem eventually_integral (x : B.intertwiningRadical n) :
    ∃ l : ℕ, (C^[l] x : G) ∈ B.level.subgroup := by
  have hx : (x : G) ∈ B.borel.U := x.property.1
  rw [← positive_map D ν hP] at hx
  obtain ⟨v, hv, he⟩ := hx
  let : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  let : TopologicalSpace (rationalPoints M.group) := rationalPointTopology k M.group.X
  let χ := CommGroupScheme.groupHom ν ≫ D.splitInclusion
  have ht := tendsto_cocharPoint_pow_conj χ D.uniformizer
    ((LocalField.valuation_lt_one_iff_tendsto_pow _).mp (pi_lt_one D)) ⟨v, hv⟩
  have ht' := ht.comp (tendsto_id.prodMk (tendsto_const_nhds (x := (⟨v, hv⟩ : unipotentPoints χ))))
  have hh := (M.topology.continuous.tendsto 1).comp ht'
  have hopen := (open_one M).mem_nhds (show M.points 1 ∈ levelOne M by simp)
  obtain ⟨l, hl⟩ := (show ∀ᶠ l : ℕ in atTop, M.points (cocharPoint χ D.uniformizer ^ l * v *
    (cocharPoint χ D.uniformizer ^ l)⁻¹) ∈ levelOne M from hh hopen).exists
  refine ⟨l, levelOne_le M ?_⟩
  have hpow (m : ℕ) : (C^[m] x : G) =
      (torusAt D ν : G) ^ m * (x : G) * ((torusAt D ν : G) ^ m)⁻¹ := by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', hC, ih, pow_succ']; group
  rw [hpow, torusAt_cochar]
  change M.points v = (x : G) at he
  rw [← he, ← map_pow, ← map_inv, ← map_mul, ← map_mul]
  exact hl

end Langlands.BaseChange.Unitary.PrincipalSeries.SimpleRootBall
