import Langlands.Representation.RealReductive.ParabolicNilradicalExpChart
import Langlands.Representation.RealReductive.RegularFixedCartan
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # The Lang map of a regular Levi element on the nilradical -/

noncomputable section

set_option autoImplicit false

open Filter Function
open scoped ContDiff Topology

namespace Langlands.RealReductive.ParabolicPair

open Langlands.LinearLieGroup Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private theorem toUnits_mem_leviUnits (z : P.leviSubgroup) :
    R.toUnits (z : G) ∈ P.leviUnits :=
  P.toUnits_mem_leviUnits_iff.mpr z.property

private theorem conj_mem_nilradicalSubgroup (z : P.leviSubgroup) (n : P.nilradicalSubgroup) :
    MulAut.conj (z : G) n ∈ P.nilradicalSubgroup := by
  apply P.toUnits_mem_contractUnits_iff.mp
  have h := P.leviUnits_le_normalizer (P.toUnits_mem_leviUnits z)
  simpa only [MulAut.conj_apply, map_mul, map_inv] using
    (Subgroup.mem_normalizer_iff.mp h _).mp (P.toUnits_mem_contractUnits_iff.mpr n.property)

/-- Conjugation by a Levi element restricts to the nilradical subgroup. -/
def nilradicalLeviConj (z : P.leviSubgroup) : P.nilradicalSubgroup →* P.nilradicalSubgroup where
  toFun n := ⟨MulAut.conj (z : G) n, P.conj_mem_nilradicalSubgroup z n⟩
  map_one' := Subtype.ext (map_one (MulAut.conj (z : G)))
  map_mul' n m := Subtype.ext (map_mul (MulAut.conj (z : G)) (n : G) (m : G))

@[simp] theorem coe_nilradicalLeviConj (z : P.leviSubgroup) (n : P.nilradicalSubgroup) :
    (P.nilradicalLeviConj z n : G) = (z : G) * n * (z : G)⁻¹ :=
  rfl

/-- The nilradical substitution `u ↦ z⁻¹ u z u⁻¹`. -/
def nilradicalLangMap (z : P.leviSubgroup) (n : P.nilradicalSubgroup) : P.nilradicalSubgroup :=
  P.nilradicalLeviConj z⁻¹ n * n⁻¹

@[simp] theorem coe_nilradicalLangMap (z : P.leviSubgroup) (n : P.nilradicalSubgroup) :
    (P.nilradicalLangMap z n : G) = (z : G)⁻¹ * n * z * (n : G)⁻¹ := by
  simp [nilradicalLangMap]

@[simp] theorem nilradicalLangMap_one (z : P.leviSubgroup) : P.nilradicalLangMap z 1 = 1 := by
  simp [nilradicalLangMap]

/-- The Lang map intertwines left translation with twisted translation. -/
theorem nilradicalLangMap_mul (z : P.leviSubgroup) (n m : P.nilradicalSubgroup) :
    P.nilradicalLangMap z (n * m) =
      P.nilradicalLeviConj z⁻¹ n * P.nilradicalLangMap z m * n⁻¹ := by
  simp only [nilradicalLangMap, map_mul, mul_inv_rev, mul_assoc]

private theorem nilradicalLangMap_conj {z a : P.leviSubgroup} (ha : Commute a z)
    (n : P.nilradicalSubgroup) :
    P.nilradicalLangMap z (P.nilradicalLeviConj a n) =
      P.nilradicalLeviConj a (P.nilradicalLangMap z n) := by
  have he : P.nilradicalLeviConj z⁻¹ (P.nilradicalLeviConj a n) =
      P.nilradicalLeviConj a (P.nilradicalLeviConj z⁻¹ n) := by
    apply Subtype.ext
    change (MulAut.conj ((z⁻¹ : P.leviSubgroup) : G) * MulAut.conj (a : G)) (n : G) = _
    change _ = (MulAut.conj (a : G) * MulAut.conj ((z⁻¹ : P.leviSubgroup) : G)) (n : G)
    have hc : Commute (a : G) (z : G) := ha.map P.leviSubgroup.subtype
    rw [← map_mul, ← map_mul, Subgroup.coe_inv, hc.inv_right.eq]
  simp only [nilradicalLangMap, map_mul, map_inv, he]

private theorem unitConjugation_mem_nilradical (z : P.leviSubgroup) {X : 𝔸}
    (hX : X ∈ P.nilradical) : unitConjugation (R.toUnits (z : G)) X ∈ P.nilradical := by
  have hE : lieSubmodule P.contractUnits P.isClosed_contractUnits = P.nilradical := by
    rw [P.nilradical_eq_lieAlgebra_inf_contractionSpace, R.lieAlgebra_toSubmodule]
    exact lieSubmodule_contractionSubgroup R.isClosed_range P.regularUnit
  rw [← hE] at hX ⊢
  refine (mem_lieSubmodule P.isClosed_contractUnits).mpr fun t => ?_
  rw [← map_smul, expUnit_unitConjugation]
  exact (Subgroup.mem_normalizer_iff.mp (P.leviUnits_le_normalizer (P.toUnits_mem_leviUnits z)) _).mp
    ((mem_lieSubmodule P.isClosed_contractUnits).mp hX t)

private def nilradicalLeviAdLinear (z : P.leviSubgroup) : Module.End ℝ P.nilradical :=
  ((unitConjugation (R.toUnits (z : G))).comp P.nilradical.subtype).codRestrict P.nilradical
    (fun X => P.unitConjugation_mem_nilradical z X.property)

/-- The adjoint action of a Levi element restricted to the nilradical. -/
def nilradicalLeviAd (z : P.leviSubgroup) : P.nilradical ≃ₗ[ℝ] P.nilradical :=
  LinearEquiv.ofLinearMap (P.nilradicalLeviAdLinear z) (P.nilradicalLeviAdLinear z⁻¹)
    (LinearMap.ext fun X => Subtype.ext (by
      change unitConjugation (R.toUnits (z : G))
        (unitConjugation (R.toUnits (z : G)⁻¹) (X : 𝔸)) = X
      rw [map_inv, unitConjugation_apply_inv]))
    (LinearMap.ext fun X => Subtype.ext (by
      change unitConjugation (R.toUnits (z : G)⁻¹)
        (unitConjugation (R.toUnits (z : G)) (X : 𝔸)) = X
      rw [map_inv, unitConjugation_inv_apply]))

theorem coe_nilradicalLeviAd (z : P.leviSubgroup) (X : P.nilradical) :
    (P.nilradicalLeviAd z X : 𝔸) = unitConjugation (R.toUnits (z : G)) (X : 𝔸) :=
  rfl

@[simp] theorem nilradicalExpHomeomorph_nilradicalLeviAd (z : P.leviSubgroup) (X : P.nilradical) :
    P.nilradicalExpHomeomorph (P.nilradicalLeviAd z X) =
      P.nilradicalLeviConj z (P.nilradicalExpHomeomorph X) := by
  apply Subtype.ext
  apply R.toUnits_injective
  rw [P.toUnits_nilradicalExpHomeomorph, P.coe_nilradicalLeviAd, expUnit_unitConjugation,
    P.coe_nilradicalLeviConj, map_mul, map_mul, map_inv, P.toUnits_nilradicalExpHomeomorph]
  rfl

/-- The differential at the identity of the nilradical Lang map. -/
def nilradicalLangLinear (z : P.leviSubgroup) : Module.End ℝ P.nilradical :=
  (P.nilradicalLeviAd z⁻¹).toLinearMap - LinearMap.id

theorem injective_nilradicalLangLinear (hR : R.IsConnectedRealPoints) (z : P.leviSubgroup)
    (hz : R.IsRegular (z : G)) : Injective (P.nilradicalLangLinear z) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro X hX
  have hle : P.nilradical ≤ R.lieAlgebra.toSubmodule := by
    rw [P.nilradical_eq_lieAlgebra_inf_contractionSpace]
    exact inf_le_left
  let Y : R.lieAlgebra := ⟨X, hle X.property⟩
  have he : unitConjugation (R.toUnits (z : G))⁻¹ (X : 𝔸) = X := by
    have h := sub_eq_zero.mp (show P.nilradicalLeviAd z⁻¹ X - X = 0 from hX)
    simpa only [P.coe_nilradicalLeviAd, Subgroup.coe_inv, map_inv] using congrArg Subtype.val h
  have hY : Y ∈ R.fixedSubalgebra (z : G) := by
    apply Subtype.ext
    change unitConjugation (R.toUnits (z : G)) (X : 𝔸) = X
    simpa only [unitConjugation_apply_inv] using
      (congrArg (unitConjugation (R.toUnits (z : G))) he).symm
  have hH : P.regularLie ∈ R.fixedSubalgebra (z : G) := by
    apply Subtype.ext
    rw [R.coe_adjoint_apply, ← R.ad_apply]
    exact z.property _ P.regular_mem
  have hLie := R.lie_eq_zero_of_mem_fixedSubalgebra_of_isRegular hR hz hH hY
  have hc : Commute P.regular (X : 𝔸) :=
    sub_eq_zero.mp (congrArg (fun Z : R.lieAlgebra => (Z : 𝔸)) hLie)
  have hcq : Commute (P.regularUnit : 𝔸) (X : 𝔸) := by
    rw [P.coe_regularUnit]
    exact hc.exp_left
  have hseq (m : ℕ) : unitConjugation (P.regularUnit ^ m)⁻¹ (X : 𝔸) = X := by
    apply unitConjugation_eq_self
    exact Commute.units_inv_left (by simpa only [Units.val_pow_eq_pow_val] using hcq.pow_left m)
  have ht := mem_contractionSpace.mp (P.nilradical_le_contractionSpace X.property)
  simp only [hseq] at ht
  exact Subtype.ext (tendsto_nhds_unique tendsto_const_nhds ht)

/-- The Lang map in global exponential coordinates. -/
def nilradicalLangCoordinates (z : P.leviSubgroup) (X : P.nilradical) : P.nilradical :=
  P.nilradicalExpHomeomorph.symm (P.nilradicalLangMap z (P.nilradicalExpHomeomorph X))

@[simp] theorem nilradicalLangCoordinates_zero (z : P.leviSubgroup) :
    P.nilradicalLangCoordinates z 0 = 0 := by
  apply P.nilradicalExpHomeomorph.injective
  simp [nilradicalLangCoordinates]

private theorem toUnits_nilradicalLangMap_exp (z : P.leviSubgroup) (X : P.nilradical) :
    (R.toUnits (P.nilradicalLangMap z (P.nilradicalExpHomeomorph X) : G) : 𝔸) =
      (R.toUnits (z : G)⁻¹ : 𝔸ˣ) * NormedSpace.exp (X : 𝔸) * (R.toUnits (z : G) : 𝔸ˣ) *
        NormedSpace.exp (-(X : 𝔸)) := by
  have hInv : (P.nilradicalExpHomeomorph X : G)⁻¹ = (P.nilradicalExpHomeomorph (-X) : G) :=
    congrArg Subtype.val (P.nilradicalExpHomeomorph_neg X).symm
  rw [P.coe_nilradicalLangMap, hInv]
  simp only [map_mul,
    P.toUnits_nilradicalExpHomeomorph, Units.val_mul, coe_expUnit, Submodule.coe_neg]

theorem contDiff_nilradicalLangCoordinates (z : P.leviSubgroup) :
    ContDiff ℝ ∞ (P.nilradicalLangCoordinates z) := by
  apply P.contDiff_nilradicalLog_comp
  simp only [P.toUnits_nilradicalLangMap_exp]
  exact ((contDiff_const.mul ((contDiff_exp 𝔸).comp P.nilradical.subtypeL.contDiff)).mul
    contDiff_const).mul ((contDiff_exp 𝔸).comp P.nilradical.subtypeL.contDiff.neg)

theorem hasFDerivAt_nilradicalLangCoordinates (z : P.leviSubgroup) :
    HasFDerivAt (P.nilradicalLangCoordinates z)
      (LinearMap.toContinuousLinearMap (P.nilradicalLangLinear z)) 0 := by
  let e := P.nilradicalExpHomeomorph
  let F := P.nilradicalLangCoordinates z
  let j := P.nilradical.subtypeL
  let V : P.nilradical → 𝔸 := fun X => (R.toUnits (e X : G) : 𝔸)
  have hV : V = NormedSpace.exp ∘ j := by
    funext X
    exact congrArg Units.val (P.toUnits_nilradicalExpHomeomorph X)
  have hVd : HasFDerivAt V j 0 := by
    rw [hV]
    have hd : HasFDerivAt NormedSpace.exp (1 : 𝔸 →L[ℝ] 𝔸) (j 0) := by
      rw [map_zero]
      exact hasFDerivAt_exp_zero
    simpa only [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] using
      hd.comp (0 : P.nilradical) j.hasFDerivAt
  have hFd : HasFDerivAt F (fderiv ℝ F 0) 0 :=
    ((P.contDiff_nilradicalLangCoordinates z).differentiable (by simp) 0).hasFDerivAt
  have hVd' : HasFDerivAt V j (F 0) := by
    rw [show F 0 = 0 from P.nilradicalLangCoordinates_zero z]
    exact hVd
  have hcompose := hVd'.comp 0 hFd
  have hformula : V ∘ F = fun X : P.nilradical =>
      unitConjugation (R.toUnits (z : G)⁻¹) (V X) * V (-X) := by
    funext X
    change ((R.toUnits (P.nilradicalExpHomeomorph (F X) : G) : 𝔸ˣ) : 𝔸) = _
    rw [show P.nilradicalExpHomeomorph (F X) = P.nilradicalLangMap z (e X) from
      e.apply_symm_apply _, P.toUnits_nilradicalLangMap_exp, hV, unitConjugation_apply,
      ← map_inv, inv_inv]
    rfl
  have hformulaD : HasFDerivAt (V ∘ F)
      ((unitConjugation (R.toUnits (z : G)⁻¹)).toContinuousLinearMap.comp j - j) 0 := by
    rw [hformula]
    let C := (unitConjugation (R.toUnits (z : G)⁻¹)).toContinuousLinearMap
    have hC := C.hasFDerivAt.comp 0 hVd
    have hVneg : HasFDerivAt V j (-(0 : P.nilradical)) := by simpa only [neg_zero] using hVd
    have hN := hVneg.comp (0 : P.nilradical) (hasFDerivAt_id (0 : P.nilradical)).neg
    have hmul := hC.fun_mul' hN
    have h0 : V 0 = 1 := by rw [hV]; simp
    have hC1 : C 1 = 1 := unitConjugation_one _
    change HasFDerivAt (fun X => C (V X) * V (-X)) (C.comp j - j) 0
    rw [sub_eq_add_neg]
    simpa only [Function.comp_apply, hC1, neg_zero, h0, MulOpposite.op_one, one_smul,
      ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id, add_comm] using hmul
  have hd := hcompose.unique hformulaD
  have hl : fderiv ℝ F 0 = LinearMap.toContinuousLinearMap (P.nilradicalLangLinear z) := by
    ext X : 1
    apply Subtype.ext
    have h := DFunLike.congr_fun hd X
    simpa only [ContinuousLinearMap.comp_apply, sub_apply,
      LinearMap.coe_toContinuousLinearMap', nilradicalLangLinear, LinearMap.sub_apply,
      LinearEquiv.coe_coe, LinearMap.id_apply, Submodule.coe_sub, P.coe_nilradicalLeviAd,
      Subgroup.coe_inv, j, Submodule.subtypeL_apply] using h
  rw [← hl]
  exact hFd

private def leviRegularExp : P.leviSubgroup :=
  ⟨R.exp P.regularLie, P.splitSubgroup_le_leviSubgroup (P.exp_mem_splitSubgroup P.regular_mem)⟩

private theorem toUnits_leviRegularExp : R.toUnits (P.leviRegularExp : G) = P.regularUnit :=
  R.toUnits_exp _

private theorem commute_leviRegularExp (z : P.leviSubgroup) : Commute P.leviRegularExp z := by
  have hc := P.commute_regularUnit (P.toUnits_mem_leviUnits z)
  rw [← P.toUnits_leviRegularExp] at hc
  exact Commute.of_map (f := R.toUnits.comp P.leviSubgroup.subtype)
    (R.toUnits_injective.comp Subtype.val_injective) hc

private theorem tendsto_nilradicalLeviAd_regular (X : P.nilradical) :
    Tendsto (fun m : ℕ => P.nilradicalLeviAd (P.leviRegularExp ^ m)⁻¹ X) atTop (𝓝 0) := by
  rw [Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff]
  simpa only [Function.comp_def, P.coe_nilradicalLeviAd, Subgroup.coe_inv, Subgroup.coe_pow,
    map_inv, map_pow, P.toUnits_leviRegularExp, Submodule.coe_zero] using
    (mem_contractionSpace.mp (P.nilradical_le_contractionSpace X.property))

private theorem nilradicalLangCoordinates_conj {z a : P.leviSubgroup} (ha : Commute a z)
    (X : P.nilradical) :
    P.nilradicalLangCoordinates z (P.nilradicalLeviAd a X) =
      P.nilradicalLeviAd a (P.nilradicalLangCoordinates z X) := by
  apply P.nilradicalExpHomeomorph.injective
  simp only [nilradicalLangCoordinates, Homeomorph.apply_symm_apply,
    P.nilradicalExpHomeomorph_nilradicalLeviAd, P.nilradicalLangMap_conj ha]

private def nilradicalLangContinuousLinearEquiv (hR : R.IsConnectedRealPoints) (z : P.leviSubgroup)
    (hz : R.IsRegular (z : G)) : P.nilradical ≃L[ℝ] P.nilradical :=
  (LinearEquiv.ofInjectiveEndo (P.nilradicalLangLinear z)
    (P.injective_nilradicalLangLinear hR z hz)).toContinuousLinearEquiv

private theorem hasFDerivAt_nilradicalLangCoordinates_equiv (hR : R.IsConnectedRealPoints)
    (z : P.leviSubgroup) (hz : R.IsRegular (z : G)) :
    HasFDerivAt (P.nilradicalLangCoordinates z)
      (P.nilradicalLangContinuousLinearEquiv hR z hz : P.nilradical →L[ℝ] P.nilradical) 0 :=
  P.hasFDerivAt_nilradicalLangCoordinates z

private def nilradicalLangLocalHomeomorph (hR : R.IsConnectedRealPoints) (z : P.leviSubgroup)
    (hz : R.IsRegular (z : G)) : OpenPartialHomeomorph P.nilradical P.nilradical :=
  (P.contDiff_nilradicalLangCoordinates z).contDiffAt.toOpenPartialHomeomorph
    (P.nilradicalLangCoordinates z) (P.hasFDerivAt_nilradicalLangCoordinates_equiv hR z hz) (by simp)

private theorem nilradicalLangLocalHomeomorph_apply (hR : R.IsConnectedRealPoints)
    (z : P.leviSubgroup) (hz : R.IsRegular (z : G)) (X : P.nilradical) :
    P.nilradicalLangLocalHomeomorph hR z hz X = P.nilradicalLangCoordinates z X :=
  rfl

private theorem zero_mem_nilradicalLangLocalHomeomorph_source (hR : R.IsConnectedRealPoints)
    (z : P.leviSubgroup) (hz : R.IsRegular (z : G)) :
    0 ∈ (P.nilradicalLangLocalHomeomorph hR z hz).source :=
  (P.contDiff_nilradicalLangCoordinates z).contDiffAt.mem_toOpenPartialHomeomorph_source
    (P.hasFDerivAt_nilradicalLangCoordinates_equiv hR z hz) (by simp)

private theorem contDiffAt_nilradicalLangLocalHomeomorph_symm_zero (hR : R.IsConnectedRealPoints)
    (z : P.leviSubgroup) (hz : R.IsRegular (z : G)) :
    ContDiffAt ℝ ∞ (P.nilradicalLangLocalHomeomorph hR z hz).symm 0 := by
  rw [← P.nilradicalLangCoordinates_zero z]
  exact (P.contDiff_nilradicalLangCoordinates z).contDiffAt.to_localInverse
    (P.hasFDerivAt_nilradicalLangCoordinates_equiv hR z hz) (by simp)

/-- Local inversion at the identity and contraction by the split element give a global
bijection in exponential coordinates. -/
theorem bijective_nilradicalLangCoordinates (hR : R.IsConnectedRealPoints)
    (z : P.leviSubgroup) (hz : R.IsRegular (z : G)) :
    Bijective (P.nilradicalLangCoordinates z) := by
  let e := P.nilradicalLangLocalHomeomorph hR z hz
  have h0 := P.zero_mem_nilradicalLangLocalHomeomorph_source hR z hz
  have h0' : 0 ∈ e.target := by
    simpa only [e, P.nilradicalLangLocalHomeomorph_apply, P.nilradicalLangCoordinates_zero] using
      e.map_source h0
  constructor
  · intro X Y h
    obtain ⟨m, hmX, hmY⟩ := (((P.tendsto_nilradicalLeviAd_regular X).eventually
      (e.open_source.mem_nhds h0)).and ((P.tendsto_nilradicalLeviAd_regular Y).eventually
      (e.open_source.mem_nhds h0))).exists
    let a := (P.leviRegularExp ^ m)⁻¹
    have hc : Commute a z := ((P.commute_leviRegularExp z).pow_left m).inv_left
    apply (P.nilradicalLeviAd a).injective
    apply e.injOn hmX hmY
    change P.nilradicalLangCoordinates z (P.nilradicalLeviAd a X) =
      P.nilradicalLangCoordinates z (P.nilradicalLeviAd a Y)
    rw [P.nilradicalLangCoordinates_conj hc, P.nilradicalLangCoordinates_conj hc, h]
  · intro Y
    obtain ⟨m, hm⟩ := ((P.tendsto_nilradicalLeviAd_regular Y).eventually
      (e.open_target.mem_nhds h0')).exists
    let a := (P.leviRegularExp ^ m)⁻¹
    have hc : Commute a z := ((P.commute_leviRegularExp z).pow_left m).inv_left
    let X := (P.nilradicalLeviAd a).symm (e.symm (P.nilradicalLeviAd a Y))
    refine ⟨X, (P.nilradicalLeviAd a).injective ?_⟩
    rw [← P.nilradicalLangCoordinates_conj hc]
    change e (P.nilradicalLeviAd a ((P.nilradicalLeviAd a).symm _)) = _
    rw [LinearEquiv.apply_symm_apply, e.right_inv hm]

private def nilradicalLangCoordinateEquiv (hR : R.IsConnectedRealPoints)
    (z : P.leviSubgroup) (hz : R.IsRegular (z : G)) : P.nilradical ≃ P.nilradical :=
  Equiv.ofBijective _ (P.bijective_nilradicalLangCoordinates hR z hz)

private theorem contDiff_nilradicalTranslateCoordinates (n m : P.nilradicalSubgroup) :
    ContDiff ℝ ∞ (fun X => P.nilradicalExpHomeomorph.symm
      (n * P.nilradicalExpHomeomorph X * m)) := by
  apply P.contDiff_nilradicalLog_comp
  simp only [Subgroup.coe_mul, map_mul, Units.val_mul]
  exact (contDiff_const.mul P.contDiff_toUnits_nilradicalExpHomeomorph).mul contDiff_const

private theorem contDiff_nilradicalLangCoordinateEquiv_symm (hR : R.IsConnectedRealPoints)
    (z : P.leviSubgroup) (hz : R.IsRegular (z : G)) :
    ContDiff ℝ ∞ (P.nilradicalLangCoordinateEquiv hR z hz).symm := by
  let e := P.nilradicalExpHomeomorph
  let L := P.nilradicalLangCoordinateEquiv hR z hz
  let p := P.nilradicalLangLocalHomeomorph hR z hz
  have hp0 : 0 ∈ p.target := by
    simpa only [p, P.nilradicalLangLocalHomeomorph_apply, P.nilradicalLangCoordinates_zero] using
      p.map_source (P.zero_mem_nilradicalLangLocalHomeomorph_source hR z hz)
  have hL0 : ContDiffAt ℝ ∞ L.symm 0 := by
    refine (P.contDiffAt_nilradicalLangLocalHomeomorph_symm_zero hR z hz).congr_of_eventuallyEq ?_
    filter_upwards [p.open_target.mem_nhds hp0] with X hX
    exact L.symm_apply_eq.mpr (p.right_inv hX).symm
  apply contDiff_iff_contDiffAt.mpr
  intro Y
  let u := e (L.symm Y)
  let a := P.nilradicalLeviConj z⁻¹ u
  let V := fun X : P.nilradical => e.symm (a⁻¹ * e X * u)
  let U := fun X : P.nilradical => e.symm (u * e X)
  have hmap (X : P.nilradical) : e (L X) = P.nilradicalLangMap z (e X) :=
    e.apply_symm_apply _
  have hu : P.nilradicalLangMap z u = e Y := by
    change P.nilradicalLangMap z (e (L.symm Y)) = e Y
    rw [← hmap, L.apply_symm_apply]
  have hV0 : V Y = 0 := by
    apply e.injective
    rw [show e (V Y) = a⁻¹ * e Y * u from e.apply_symm_apply _, ← hu]
    simp [nilradicalLangMap, a, e]
  have hV : ContDiffAt ℝ ∞ V Y := (P.contDiff_nilradicalTranslateCoordinates a⁻¹ u).contDiffAt
  have hU : ContDiff ℝ ∞ U := by
    simpa only [mul_one] using P.contDiff_nilradicalTranslateCoordinates u 1
  have hS : ContDiffAt ℝ ∞ (fun X => L.symm (V X)) Y := by
    have h := hL0
    rw [← hV0] at h
    exact h.comp Y hV
  refine (hU.contDiffAt.comp Y hS).congr_of_eventuallyEq (Eventually.of_forall fun X => ?_)
  apply L.symm_apply_eq.mpr
  apply e.injective
  change e X = e (L (U (L.symm (V X))))
  rw [hmap, show e (U (L.symm (V X))) = u * e (L.symm (V X)) from e.apply_symm_apply _,
    P.nilradicalLangMap_mul, ← hmap, L.apply_symm_apply,
    show e (V X) = a⁻¹ * e X * u from e.apply_symm_apply _]
  change e X = a * (a⁻¹ * e X * u) * u⁻¹
  simp [mul_assoc, ← mul_assoc a a⁻¹]

/-- The Lang map of a regular Levi element is a homeomorphism of the nilradical subgroup. -/
def nilradicalLangHomeomorph (hR : R.IsConnectedRealPoints)
    (z : P.leviSubgroup) (hz : R.IsRegular (z : G)) :
    P.nilradicalSubgroup ≃ₜ P.nilradicalSubgroup :=
  P.nilradicalExpHomeomorph.symm.trans <| Homeomorph.trans
    { toEquiv := P.nilradicalLangCoordinateEquiv hR z hz
      continuous_toFun := (P.contDiff_nilradicalLangCoordinates z).continuous
      continuous_invFun := (P.contDiff_nilradicalLangCoordinateEquiv_symm hR z hz).continuous }
    P.nilradicalExpHomeomorph

@[simp] theorem nilradicalLangHomeomorph_apply (hR : R.IsConnectedRealPoints)
    (z : P.leviSubgroup) (hz : R.IsRegular (z : G)) (n : P.nilradicalSubgroup) :
    P.nilradicalLangHomeomorph hR z hz n = P.nilradicalLangMap z n := by
  simp [nilradicalLangHomeomorph, nilradicalLangCoordinateEquiv, nilradicalLangCoordinates]

theorem contDiff_nilradicalLangHomeomorph_symm (hR : R.IsConnectedRealPoints)
    (z : P.leviSubgroup) (hz : R.IsRegular (z : G)) :
    ContDiff ℝ ∞ (fun X => P.nilradicalExpHomeomorph.symm
      ((P.nilradicalLangHomeomorph hR z hz).symm (P.nilradicalExpHomeomorph X))) := by
  let e := P.nilradicalExpHomeomorph
  let L := P.nilradicalLangCoordinateEquiv hR z hz
  change ContDiff ℝ ∞ (fun X => e.symm (e (L.symm (e.symm (e X)))))
  simpa only [Homeomorph.symm_apply_apply] using
    P.contDiff_nilradicalLangCoordinateEquiv_symm hR z hz

end Langlands.RealReductive.ParabolicPair
