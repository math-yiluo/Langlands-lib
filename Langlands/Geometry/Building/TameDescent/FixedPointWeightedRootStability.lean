import Langlands.Geometry.Building.TameDescent.FixedPointExtendedRootDepth
import Langlands.GroupScheme.Rational.RootSubgroupFixedByEndomorphism
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism

/-! # Stability of weighted root filtrations under the fixed-point action -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.GroupScheme

variable {k : Type u} [Field k]
  {G H : GroupScheme (Spec (CommRingCat.of k))}

/-- The action of group-scheme automorphisms on the actual rational points. -/
def rationalPoints.aut (H : GroupScheme (Spec (CommRingCat.of k))) :
    Aut H →* MulAut (rationalPoints H) where
  toFun e := rationalPoints.mapEquiv e.asIso
  map_one' := MulEquiv.ext fun g => by
    change rationalPoints.map (𝟙 H) g = g
    simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
  map_mul' e f := MulEquiv.ext fun g => by
    change rationalPoints.map (e * f).asIso.hom g =
      rationalPoints.map e.asIso.hom (rationalPoints.map f.asIso.hom g)
    rw [Aut.mul_asIso, Iso.trans_hom, rationalPoints.map_comp_apply]

variable {Θ : Type u} [Group Θ]

/-- The fixed-point action in coordinates conjugated by the inverse of `h`. -/
def conjugatedFixedPointAction (θ : Θ →* Aut H) (h : rationalPoints H) : Θ →* Aut H :=
  (MulAut.conj (Aut.of (H.innerIso h))⁻¹).toMonoidHom.comp θ

theorem conjugatedFixedPointAction_hom (θ : Θ →* Aut H) (h : rationalPoints H) (s : Θ) :
    (conjugatedFixedPointAction θ h s).asIso.hom =
      (H.innerIso h).hom ≫ (θ s).asIso.hom ≫ (H.innerIso h).inv := by
  change (((Aut.of (H.innerIso h))⁻¹ * θ s) * ((Aut.of (H.innerIso h))⁻¹)⁻¹).asIso.hom = _
  rw [inv_inv, Aut.mul_asIso, Aut.mul_asIso, Iso.trans_hom, Iso.trans_hom,
    Aut.inv_asIso, Iso.symm_hom]

end Langlands.GroupScheme

namespace Langlands.Geometry.Building.IsFixedPointRepresentation

variable {k : Type u} [Field k]
  {G H : GroupScheme (Spec (CommRingCat.of k))} {Θ : Type u} [Group Θ]

variable {θ : Θ →* Aut H} {c : G ⟶ H} (hc : IsFixedPointRepresentation θ c)

include hc in
/-- The fixed-point embedding is pointwise fixed as a scheme morphism. -/
theorem comp_action (s : Θ) : c ≫ (θ s).asIso.hom = c := by
  apply hom_ext_points
  intro A z
  rw [Grp.comp_hom_hom, ← Category.assoc]
  exact (hc.2 A (z ≫ c.hom.hom)).mp ⟨z, rfl⟩ s

include hc in
/-- Conjugating the action and the representing inclusion transports the
fixed-point functor on every test scheme. -/
theorem conjugated (h : rationalPoints H) :
    IsFixedPointRepresentation (conjugatedFixedPointAction θ h) (c ≫ (H.innerIso h).inv) := by
  let I := H.innerIso h
  let : Mono c.hom.hom := hc.1
  constructor
  · rw [Grp.comp_hom_hom]
    infer_instance
  intro A z
  have hz (s : Θ) : z ≫ (conjugatedFixedPointAction θ h s).asIso.hom.hom.hom = z ↔
      (z ≫ I.hom.hom.hom) ≫ (θ s).asIso.hom.hom.hom = z ≫ I.hom.hom.hom := by
    rw [conjugatedFixedPointAction_hom, Grp.comp_hom_hom, Grp.comp_hom_hom]
    change z ≫ I.hom.hom.hom ≫ (θ s).asIso.hom.hom.hom ≫ I.inv.hom.hom = z ↔ _
    rw [← cancel_mono I.hom.hom.hom]
    simp only [Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Category.comp_id]
  rw [show (∀ s : Θ, z ≫ (conjugatedFixedPointAction θ h s).asIso.hom.hom.hom = z) ↔
    ∀ s : Θ, (z ≫ I.hom.hom.hom) ≫ (θ s).asIso.hom.hom.hom = z ≫ I.hom.hom.hom from
      forall_congr' hz, ← hc.2 A (z ≫ I.hom.hom.hom)]
  apply exists_congr
  intro g
  rw [Grp.comp_hom_hom]
  change g ≫ c.hom.hom ≫ I.inv.hom.hom = z ↔ _
  rw [← cancel_mono I.hom.hom.hom]
  simp only [Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Category.comp_id]

end Langlands.Geometry.Building.IsFixedPointRepresentation

namespace Langlands.Geometry.Building.MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

set_option maxHeartbeats 1300000 in
/-- The weighted ordinary group is the restricted root group intersected
with the full fixer of a translated apartment point. -/
theorem exists_torusRestrictedRootDepthSubgroup_eq_inf_fixer
    (BG : BuildingData F G) (BH : BuildingData F H)
    (q : BG.S ⟶ BH.S) (a : BG.Apartment →ᵃ[ℝ] BH.Apartment)
    (hlin : a.linear.comp (rootAnnihilator BG.i).mkQ =
      (rootAnnihilator BH.i).mkQ.comp (cocharacterMapReal q))
    (hroots : ∀ b ∈ relativeRoots BH.i, q ≫ b ∈ relativeRoots BG.i)
    (x : BG.Apartment) (α : relativeRoots BG.i) (r : ℝ) :
    ∃ y : BG.Apartment, torusRestrictedRootDepthSubgroup (a x).isValuation q α.val r =
      rootGroupPoints (CommGroupScheme.groupHom q ≫ BH.i) α.val ⊓
        BH.fixer (BH.apartmentMap (a y)) := by
  obtain ⟨y, -, -, htrans⟩ := exists_rootDepth_translate_to_zero BG BH q a hlin hroots x α r
  let : Smooth H.X.hom := BH.isConnectedReductive.smooth
  let hE : RelativeRoot.HasOppositeFactorPairs BH.i := fun b hb g hg hg1 =>
    ((rootRankOneFactorization (UnramifiedClosure F) H BH.isConnectedReductive
      BH.S BH.i BH.isMaximalSplitTorus) b hb g hg hg1).1.exists
  refine ⟨y, ?_⟩
  change _ = _ ⊓ BH.apartment.reducedFixer (BH.apartment.apartmentMap (a y))
  rw [BH.apartment.restrictedRootGroupPoints_inf_reducedFixer_eq_depthZero
    BH.isConnectedReductive BH.isMaximalSplitTorus BG.isMaximalSplitTorus.isSplitSubtorus.1
    hE q α.val α.property.1 (a y)]
  unfold torusRestrictedRootDepthSubgroup
  simp only [mul_zero]
  congr 1
  funext b
  congr 1
  funext hb
  congr 1
  funext m
  congr 1
  funext hm
  congr 1
  funext hbm
  exact (htrans ⟨b, hb⟩ m hbm).1.symm

/-- The weighted restricted root filtration at a point of the fixed
apartment is preserved by the conjugated action. -/
def FixedPointWeightedRootStabilityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (H G : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F))))
    [IsAffineHom H.X.hom] [IsAffineHom G.X.hom]
    (Θ : Type u) [Group Θ] (θ : Θ →* Aut H) (c : G ⟶ H),
    IsFixedPointRepresentation θ c →
    ∀ (BG : BuildingData F G) (BH : BuildingData F H)
      (ρ : Θ →* Equiv.Perm BH.ReducedBuilding),
      IsThetaBuildingAction F θ BH ρ →
    ∀ emb : BG.ReducedBuilding → BH.ReducedBuilding,
      IsFixedPointEmbedding BG BH c ρ emb →
    ∀ (h : rationalPoints H) (q : BG.S ⟶ BH.S) (a : BG.Apartment →ᵃ[ℝ] BH.Apartment),
      CommGroupScheme.groupHom q ≫ BH.i ≫ (H.innerIso h).hom = BG.i ≫ c →
      (∀ y : BG.Apartment, emb (BG.apartmentMap y) = h • BH.apartmentMap (a y)) →
      (∀ b ∈ relativeRoots BH.i, q ≫ b ∈ relativeRoots BG.i) →
    ∀ (x : BG.Apartment) (α : relativeRoots BG.i) (d : DepthIndex) (s : Θ),
      let W := BH.apartment.torusRestrictedDepthFiltration (a x) q α.val d
      ∀ g ∈ W, rationalPoints.aut H (conjugatedFixedPointAction θ h s) g ∈ W

set_option maxHeartbeats 1600000 in
theorem fixedPointWeightedRootStability : FixedPointWeightedRootStabilityStatement.{u} := by
  intro F _ _ _ _ H G _ _ Θ _ θ c hc BG BH ρ hρ emb hemb h q a htor ha hroots x α d s
  let I := H.innerIso h
  let E := (conjugatedFixedPointAction θ h s).asIso.hom
  let j := c ≫ I.inv
  have hE : E = I.hom ≫ (θ s).asIso.hom ≫ I.inv := conjugatedFixedPointAction_hom θ h s
  have htor' : CommGroupScheme.groupHom q ≫ BH.i = BG.i ≫ j := by
    change CommGroupScheme.groupHom q ≫ BH.i ≫ I.hom = BG.i ≫ c at htor
    have h := congrArg (fun z : BG.S.toGrp ⟶ H => z ≫ I.inv) htor
    simpa only [j, Category.assoc, Iso.hom_inv_id, Category.comp_id] using h
  have hj : j ≫ E = j := (hc.conjugated h).comp_action s
  have htorfix : (CommGroupScheme.groupHom q ≫ BH.i) ≫ E = CommGroupScheme.groupHom q ≫ BH.i := by
    rw [htor', Category.assoc, hj]
  obtain ⟨z, b, hb⟩ := hρ s
  have heq (g : rationalPoints H) (v : BH.ReducedBuilding) :
      ρ s (g • v) = rationalPoints.map (θ s).asIso.hom g • ρ s v := by
    obtain ⟨k, y, rfl⟩ := BH.exists_smul_apartmentMap v
    rw [← mul_smul, hb.map_smul_apartmentMap, hb.map_smul_apartmentMap,
      map_mul, mul_assoc, mul_smul]
  have hapfix (y : BG.Apartment) : ρ s (h • BH.apartmentMap (a y)) = h • BH.apartmentMap (a y) := by
    rw [← ha]
    have hr : emb (BG.apartmentMap y) ∈ Set.range emb := ⟨_, rfl⟩
    rw [hemb.range_eq] at hr
    exact hr s
  have hfix (y : BG.Apartment) (g : rationalPoints H)
      (hg : g ∈ BH.fixer (BH.apartmentMap (a y))) :
      rationalPoints.map E g ∈ BH.fixer (BH.apartmentMap (a y)) := by
    rw [BH.mem_fixer] at hg ⊢
    let v := BH.apartmentMap (a y)
    have hι : rationalPoints.map I.hom g • (h • v) = h • v := by
      change rationalPoints.map (H.innerIso h).hom g • (h • v) = h • v
      rw [rationalPoints_map_innerIso]
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_smul, inv_smul_smul, hg, v]
    have hι' := congrArg (ρ s) hι
    rw [heq, hapfix] at hι'
    have hh := congrArg (fun w : BH.ReducedBuilding => h⁻¹ • w) hι'
    rw [hE, rationalPoints.map_comp_apply, rationalPoints.map_comp_apply]
    change rationalPoints.map (H.innerIso h).inv _ • v = v
    rw [rationalPoints_map_innerIso_inv]
    simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, mul_smul, inv_smul_smul]
      using hh
  have hlin := equivariantApartmentLinearPart F G H BG BH c h q a htor emb hemb.equivariant ha
  have hord (r : ℝ) (g : rationalPoints H)
      (hg : g ∈ torusRestrictedRootDepthSubgroup (a x).isValuation q α.val r) :
      rationalPoints.map E g ∈ torusRestrictedRootDepthSubgroup (a x).isValuation q α.val r := by
    obtain ⟨y, hy⟩ := exists_torusRestrictedRootDepthSubgroup_eq_inf_fixer BG BH q a hlin
      hroots x α r
    rw [hy] at hg ⊢
    exact ⟨RelativeRoot.comp_mem_subgroup_of_fixes_torus _ E htorfix α.val hg.1,
      hfix y g hg.2⟩
  change ∀ g ∈ BH.apartment.torusRestrictedDepthFiltration (a x) q α.val d,
    rationalPoints.map E g ∈ BH.apartment.torusRestrictedDepthFiltration (a x) q α.val d
  induction d using DepthIndex.ind with
  | ord r =>
    rw [KPApartmentData.torusRestrictedDepthFiltration_ord]
    exact hord r
  | strict r =>
    rw [KPApartmentData.torusRestrictedDepthFiltration_strict]
    let : Nonempty (Set.Ioi r) := ⟨⟨r + 1, show r < r + 1 by linarith⟩⟩
    have hdir := BH.apartment.torusRestrictedRootDepthSubgroup_directed (a x) q α.val r
    intro g hg
    rw [Subgroup.mem_iSup_of_directed hdir] at hg ⊢
    obtain ⟨t, ht⟩ := hg
    exact ⟨t, hord t g ht⟩
  | top =>
    rw [KPApartmentData.torusRestrictedDepthFiltration_top]
    intro g hg
    rw [Subgroup.mem_bot.mp hg, map_one]
    exact Subgroup.one_mem _

end Langlands.Geometry.Building.MaximalUnramified
