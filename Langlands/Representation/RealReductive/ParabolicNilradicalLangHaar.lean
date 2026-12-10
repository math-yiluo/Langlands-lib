import Langlands.Representation.RealReductive.ParabolicNilradicalLangMap
import Langlands.Analysis.Local.ModularCharacterContinuity
import Langlands.Geometry.Manifold.LinearLieGroup.ConjugationJacobian
import Langlands.Geometry.Manifold.LinearLieGroup.ConjugationPushforward

/-! # The Haar Jacobian of the nilradical Lang map -/

noncomputable section

set_option autoImplicit false

open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff ENNReal NNReal Topology

namespace Langlands.RealReductive.ParabolicPair

open Langlands.LinearLieGroup Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "N" => P.nilradicalSubgroup

private local instance : LocallyCompactSpace N :=
  P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance

private local instance : SecondCountableTopology N :=
  P.nilradicalExpHomeomorph.symm.secondCountableTopology

private def nilradicalLeviConjEquiv (z : P.leviSubgroup) : N ≃ₜ* N where
  toFun := P.nilradicalLeviConj z
  invFun := P.nilradicalLeviConj z⁻¹
  left_inv n := Subtype.ext (by
    simp only [P.coe_nilradicalLeviConj, Subgroup.coe_inv, inv_inv]
    group)
  right_inv n := Subtype.ext (by
    simp only [P.coe_nilradicalLeviConj, Subgroup.coe_inv, inv_inv]
    group)
  map_mul' := map_mul (P.nilradicalLeviConj z)
  continuous_toFun := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  continuous_invFun := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

private theorem tendsto_nilradicalLeviConj_regular (n : N) :
    let a : P.leviSubgroup :=
      ⟨R.exp P.regularLie, P.splitSubgroup_le_leviSubgroup (P.exp_mem_splitSubgroup P.regular_mem)⟩
    Tendsto (fun m : ℕ => P.nilradicalLeviConj ((a ^ m)⁻¹) n) atTop (𝓝 1) := by
  dsimp only
  have ha : R.toUnits (R.exp P.regularLie) = P.regularUnit := R.toUnits_exp _
  have h := (mem_contractionSubgroup.mp (P.toUnits_mem_contractUnits_iff.mpr n.property)).2
  rw [(R.isEmbedding.comp Topology.IsEmbedding.subtypeVal).tendsto_nhds_iff]
  change Tendsto (fun m : ℕ => MulAut.conj (P.regularUnit ^ m)⁻¹ (R.toUnits (n : G)))
    atTop (𝓝 1) at h
  simp only [MulAut.conj_apply, inv_inv] at h
  simpa only [Function.comp_def, P.coe_nilradicalLeviConj, Subgroup.coe_inv, Subgroup.coe_pow,
    inv_inv, Subgroup.coe_one, map_mul, map_one, map_pow, map_inv, ha] using h

private theorem modularCharacter_nilradicalLeviConj (z : P.leviSubgroup) (n : N) :
    modularCharacter (P.nilradicalLeviConj z n) = modularCharacter n := by
  let : MeasurableSpace N := borel N
  let : BorelSpace N := ⟨rfl⟩
  let e := P.nilradicalLeviConjEquiv z
  let μ : Measure N := haar
  have : IsHaarMeasure (μ.map e) := e.isHaarMeasure_map μ
  have hem : Measurable (e : N → N) := e.continuous.measurable
  have he : (μ.map e).map (· * e n) = (μ.map (· * n)).map e := by
    rw [map_map (measurable_mul_const _) hem, map_map hem (measurable_mul_const _)]
    congr 1
    funext x
    exact (map_mul e x n).symm
  change modularCharacterFun (e n) = modularCharacterFun n
  rw [modularCharacterFun_eq_haarScalarFactor (μ.map e), modularCharacterFun_eq_haarScalarFactor μ,
    ← haarScalarFactor_map (μ.map (· * n)) μ e]
  congr 1

private theorem modularCharacter_nilradical_eq_one (n : N) : modularCharacter n = 1 := by
  have h := (Langlands.Haar.continuous_modularCharacter_of_locallyCompact.tendsto (1 : N)).comp
    (P.tendsto_nilradicalLeviConj_regular n)
  simp only [Function.comp_def, P.modularCharacter_nilradicalLeviConj, map_one] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

/-- Every left Haar measure on the nilradical subgroup is right invariant. -/
theorem isMulRightInvariant_nilradical [MeasurableSpace N] [BorelSpace N]
    (μ : Measure N) [IsHaarMeasure μ] : IsMulRightInvariant μ where
  map_mul_right_eq_self n := by
    rw [map_right_mul_eq_modularCharacterFun_smul μ n,
      show modularCharacterFun n = 1 from P.modularCharacter_nilradical_eq_one n, one_smul]

private theorem map_nilradicalLangHomeomorph_symm_eq_smul [MeasurableSpace N] [BorelSpace N]
    (μ : Measure N) [IsHaarMeasure μ] (hR : R.IsConnectedRealPoints) (z : P.leviSubgroup)
    (hz : R.IsRegular (z : G)) :
    ∃ c : ℝ≥0, μ.map (P.nilradicalLangHomeomorph hR z hz).symm = c • μ := by
  let e := P.nilradicalLangHomeomorph hR z hz
  let μ' := μ.map e.symm
  let : IsMulRightInvariant μ := P.isMulRightInvariant_nilradical μ
  have : IsFiniteMeasureOnCompacts μ' := IsFiniteMeasureOnCompacts.map μ e.symm
  have : IsMulLeftInvariant μ' := by
    constructor
    intro n
    let a := P.nilradicalLeviConj z⁻¹ n
    let T : N → N := fun g => a * g * n⁻¹
    have hT : Continuous T := (continuous_const.mul continuous_id).mul continuous_const
    have hTμ : μ.map T = μ := by
      change μ.map ((· * n⁻¹) ∘ (a * ·)) = μ
      rw [← map_map (measurable_mul_const _) (measurable_const_mul _),
        map_mul_left_eq_self, map_mul_right_eq_self]
    have he : (n * ·) ∘ e.symm = e.symm ∘ T := by
      funext g
      apply e.injective
      simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
      rw [show e (n * e.symm g) = P.nilradicalLangMap z (n * e.symm g) from
        P.nilradicalLangHomeomorph_apply hR z hz _, P.nilradicalLangMap_mul]
      rw [← P.nilradicalLangHomeomorph_apply hR z hz, e.apply_symm_apply]
    rw [show μ' = μ.map e.symm from rfl, map_map (measurable_const_mul _) e.symm.continuous.measurable,
      he, ← map_map e.symm.continuous.measurable hT.measurable, hTμ]
  exact ⟨haarScalarFactor μ' μ, isMulLeftInvariant_eq_smul μ' μ⟩

private def nilradicalUnitsEquiv : N ≃ₜ* P.contractUnits := by
  let f : N →* P.contractUnits :=
    (R.toUnits.comp P.nilradicalSubgroup.subtype).codRestrict P.contractUnits
      fun n => P.toUnits_mem_contractUnits_iff.mpr n.property
  have hf : Topology.IsEmbedding f :=
    Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
      (R.isEmbedding.comp Topology.IsEmbedding.subtypeVal)
  have hsurj : Surjective f := by
    intro p
    obtain ⟨n, hn⟩ := P.contractUnits_le_range p.property
    exact ⟨⟨n, P.toUnits_mem_contractUnits_iff.mp (hn ▸ p.property)⟩, Subtype.ext hn⟩
  let e := MulEquiv.ofBijective f ⟨hf.injective, hsurj⟩
  refine { toMulEquiv := e, continuous_toFun := hf.continuous, continuous_invFun := ?_ }
  apply hf.continuous_iff.mpr
  have he : f ∘ e.symm = id := funext e.apply_symm_apply
  change Continuous (f ∘ e.symm)
  rw [he]
  exact continuous_id

private theorem isExpLieAlgebra_nilradicalUnits : IsExpLieAlgebra P.contractUnits P.nilradical := by
  have he : lieSubmodule P.contractUnits P.isClosed_contractUnits = P.nilradical := by
    rw [P.nilradical_eq_lieAlgebra_inf_contractionSpace, R.lieAlgebra_toSubmodule]
    exact lieSubmodule_contractionSubgroup R.isClosed_range P.regularUnit
  rw [← he]
  exact isExpLieAlgebra_of_isClosed P.contractUnits P.isClosed_contractUnits

private theorem exists_nilradicalExpChartDensity [MeasurableSpace N] [BorelSpace N]
    (μ : Measure N) [IsHaarMeasure μ] {d : ℕ} (b : Module.Basis (Fin d) ℝ P.nilradical) :
    ∃ (U : Set (Fin d → ℝ)) (δ : (Fin d → ℝ) → ℝ),
      IsOpen U ∧ 0 ∈ U ∧ Continuous δ ∧ (∀ x, 0 ≤ δ x) ∧ 0 < δ 0 ∧
      IsChartDensity μ (P.nilradicalExpHomeomorph ∘ b.equivFun.symm) U δ := by
  let e := P.nilradicalUnitsEquiv
  let A := P.nilradicalExpHomeomorph ∘ b.equivFun.symm
  let Ψ : (Fin d → ℝ) → P.contractUnits := e ∘ A
  let j := P.nilradical.subtypeL.comp b.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let : MeasurableSpace P.contractUnits := borel P.contractUnits
  let : BorelSpace P.contractUnits := ⟨rfl⟩
  have hem : Measurable (e : N → P.contractUnits) := e.continuous.measurable
  have : IsHaarMeasure (μ.map e) := e.isHaarMeasure_map μ
  have hΨ : (fun x => (Ψ x : 𝔸ˣ)) = fun x => expUnit 𝔸 (j x) := by
    funext x
    change R.toUnits (P.nilradicalExpHomeomorph (b.equivFun.symm x) : G) =
      expUnit 𝔸 ((b.equivFun.symm x : P.nilradical) : 𝔸)
    exact P.toUnits_nilradicalExpHomeomorph (b.equivFun.symm x)
  have hΨc : ContDiff ℝ 1 (fun x => ((Ψ x : 𝔸ˣ) : 𝔸)) := by
    change ContDiff ℝ 1 (Units.val ∘ fun x => (Ψ x : 𝔸ˣ))
    rw [hΨ]
    exact (contDiff_exp 𝔸).comp j.contDiff
  obtain ⟨κ, hκ, hchart⟩ := P.isExpLieAlgebra_nilradicalUnits.exists_isChartDensity_leftJacobian
    (μ.map e) b
  obtain ⟨U, _, hU, h0, hd⟩ := hchart Ψ univ isOpen_univ hΨc.contDiffOn 0 (mem_univ 0)
  have hdet : (leftJacobian b Ψ 0).det = 1 := by
    rw [det_leftJacobian_of_eq b LinearMap.id (fun x => ?_), LinearMap.det_id]
    rw [hΨ, leftDeriv_expUnit_comp_zero]
    rfl
  refine ⟨U, fun x => κ * |(leftJacobian b Ψ x).det|, hU, h0,
    continuous_const.mul (IsExpLieAlgebra.continuous_det_leftJacobian b hΨc).abs,
    fun x => mul_nonneg hκ.le (abs_nonneg _), by simpa only [hdet, abs_one, mul_one] using hκ,
    ?_⟩
  intro S hS hSm hSi
  rw [← hd S hS hSm (e.injective.comp_injOn hSi), show Ψ '' S = e '' (A '' S) from image_comp _ _ _]
  have hAm : MeasurableSet (A '' S) := by
    let a := b.equivFun.symm.toContinuousLinearEquiv.toHomeomorph.trans P.nilradicalExpHomeomorph
    exact a.measurableEmbedding.measurableSet_image' hSm
  have heAm : MeasurableSet (e '' (A '' S)) :=
    e.toHomeomorph.measurableEmbedding.measurableSet_image' hAm
  rw [map_apply hem heAm, e.injective.preimage_image]

/-- The absolute determinant of the nilradical Lang differential at the identity. -/
noncomputable def nilradicalLangJacobian (z : P.leviSubgroup) : ℝ :=
  |LinearMap.det (P.nilradicalLangLinear z)|

/-- Substituting the nilradical Lang map multiplies Haar measure in its source by the absolute
determinant of `Ad(z⁻¹) - 1` on the nilradical. -/
theorem map_nilradicalLangHomeomorph_symm [MeasurableSpace N] [BorelSpace N]
    (μ : Measure N) [IsHaarMeasure μ] (hR : R.IsConnectedRealPoints) (z : P.leviSubgroup)
    (hz : R.IsRegular (z : G)) :
    μ.map (P.nilradicalLangHomeomorph hR z hz).symm =
      ENNReal.ofReal (P.nilradicalLangJacobian z) • μ := by
  let e := P.nilradicalLangHomeomorph hR z hz
  obtain ⟨c, hc⟩ := P.map_nilradicalLangHomeomorph_symm_eq_smul μ hR z hz
  let b := Module.finBasis ℝ P.nilradical
  let B := b.equivFun.toContinuousLinearEquiv
  let A := B.symm.toHomeomorph.trans P.nilradicalExpHomeomorph
  let φ := B ∘ P.nilradicalLangCoordinates z ∘ B.symm
  have hφ : ContDiff ℝ 1 φ :=
    B.contDiff.comp (((P.contDiff_nilradicalLangCoordinates z).of_le (by simp)).comp B.symm.contDiff)
  have hφ₀ : φ 0 = 0 := by simp [φ]
  have hAφ : (A : _ → N) ∘ φ = e ∘ A := by
    funext v
    change P.nilradicalExpHomeomorph (B.symm (B (P.nilradicalLangCoordinates z (B.symm v)))) = _
    rw [B.symm_apply_apply, nilradicalLangCoordinates, Homeomorph.apply_symm_apply]
    exact (P.nilradicalLangHomeomorph_apply hR z hz _).symm
  obtain ⟨U, δ, hU, h0, hδ, hδn, hδp, hchart⟩ := P.exists_nilradicalExpChartDensity μ b
  change IsChartDensity μ A U δ at hchart
  let V := U ∩ φ ⁻¹' U
  have hV : IsOpen V := hU.inter (hU.preimage hφ.continuous)
  have hV₀ : (0 : Fin _ → ℝ) ∈ V := ⟨h0, by simpa only [mem_preimage, hφ₀] using h0⟩
  have hd : IsChartDensity μ (e ∘ A) V (fun v => δ (φ v) * |(fderiv ℝ φ v).det|) := by
    rw [← hAφ]
    exact hchart.comp (fun v _ => (hφ.differentiable one_ne_zero v).hasFDerivAt)
      (fun _ hv => hv.2)
  have hscaled : IsChartDensity μ (e ∘ A) V (fun v => (c : ℝ) * δ v) := by
    intro S hS hSm _
    have hAS : MeasurableSet (A '' S) := A.measurableEmbedding.measurableSet_image' hSm
    rw [image_comp, e.image_eq_preimage_symm, ← map_apply e.symm.continuous.measurable hAS, hc,
      Measure.smul_apply, hchart S (hS.trans inter_subset_left) hSm A.injective.injOn]
    simp only [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    rw [lintegral_const_mul _ hδ.measurable.ennreal_ofReal]
    rfl
  have hcompare := hd.eqOn hscaled hV (e.injective.comp A.injective).injOn
    (((hδ.comp hφ.continuous).mul
      (ContinuousLinearMap.continuous_det.comp (hφ.continuous_fderiv one_ne_zero)).abs).continuousOn)
    (continuous_const.mul hδ).continuousOn
    (fun v _ => mul_nonneg (hδn _) (abs_nonneg _))
    (fun v _ => mul_nonneg c.coe_nonneg (hδn _)) hV₀
  change δ (φ 0) * |(fderiv ℝ φ 0).det| = (c : ℝ) * δ 0 at hcompare
  have hder : HasFDerivAt φ (B.toContinuousLinearMap.comp
      ((LinearMap.toContinuousLinearMap (P.nilradicalLangLinear z)).comp
        B.symm.toContinuousLinearMap)) 0 := by
    have hL : HasFDerivAt (P.nilradicalLangCoordinates z)
        (LinearMap.toContinuousLinearMap (P.nilradicalLangLinear z)) (B.symm 0) := by
      rw [map_zero]
      exact P.hasFDerivAt_nilradicalLangCoordinates z
    exact B.toContinuousLinearMap.hasFDerivAt.comp 0
      (hL.comp 0 B.symm.toContinuousLinearMap.hasFDerivAt)
  have hdet : (fderiv ℝ φ 0).det = LinearMap.det (P.nilradicalLangLinear z) := by
    rw [hder.fderiv]
    exact LinearMap.det_conj _ b.equivFun
  rw [hφ₀, hdet, mul_comm (δ 0)] at hcompare
  have heq : |LinearMap.det (P.nilradicalLangLinear z)| = (c : ℝ) :=
    (mul_right_cancel₀ hδp.ne') hcompare
  rw [nilradicalLangJacobian, heq, ENNReal.ofReal_coe_nnreal]
  exact hc

/-- Substitution by the nilradical Lang map for nonnegative integrals. -/
theorem lintegral_nilradicalLangSubstitution [MeasurableSpace N] [BorelSpace N]
    (μ : Measure N) [IsHaarMeasure μ] (hR : R.IsConnectedRealPoints) (z : P.leviSubgroup)
    (hz : R.IsRegular (z : G)) (f : N → ℝ≥0∞) :
    (∫⁻ n, f n ∂μ) = ENNReal.ofReal (P.nilradicalLangJacobian z) *
      ∫⁻ u, f (P.nilradicalLangMap z u) ∂μ := by
  let e := P.nilradicalLangHomeomorph hR z hz
  have he := e.symm.measurableEmbedding.lintegral_map (μ := μ) (f ∘ e)
  simp only [Function.comp_apply, Homeomorph.apply_symm_apply] at he
  simpa only [e, P.map_nilradicalLangHomeomorph_symm μ hR z hz, lintegral_smul_measure,
    smul_eq_mul, P.nilradicalLangHomeomorph_apply] using he.symm

/-- Substitution by the nilradical Lang map for Bochner integrals. -/
theorem integral_nilradicalLangSubstitution [MeasurableSpace N] [BorelSpace N]
    (μ : Measure N) [IsHaarMeasure μ] (hR : R.IsConnectedRealPoints) (z : P.leviSubgroup)
    (hz : R.IsRegular (z : G)) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : N → E) :
    (∫ n, f n ∂μ) = P.nilradicalLangJacobian z •
      ∫ u, f (P.nilradicalLangMap z u) ∂μ := by
  let e := P.nilradicalLangHomeomorph hR z hz
  have he := e.symm.measurableEmbedding.integral_map (μ := μ) (f ∘ e)
  simp only [Function.comp_apply, Homeomorph.apply_symm_apply] at he
  simpa only [e, P.map_nilradicalLangHomeomorph_symm μ hR z hz, integral_smul_measure,
    ENNReal.toReal_ofReal (show 0 ≤ P.nilradicalLangJacobian z from abs_nonneg _),
    P.nilradicalLangHomeomorph_apply] using he.symm

/-- The nilradical Lang substitution preserves integrability for a regular Levi element. -/
theorem integrable_nilradicalLangSubstitution_iff [MeasurableSpace N] [BorelSpace N]
    (μ : Measure N) [IsHaarMeasure μ] (hR : R.IsConnectedRealPoints) (z : P.leviSubgroup)
    (hz : R.IsRegular (z : G)) {E : Type*} [NormedAddCommGroup E] (f : N → E) :
    Integrable f μ ↔ Integrable (f ∘ P.nilradicalLangMap z) μ := by
  let e := P.nilradicalLangHomeomorph hR z hz
  have hd : 0 < P.nilradicalLangJacobian z := by
    rw [nilradicalLangJacobian, abs_pos, ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff]
    exact LinearMap.ker_eq_bot.mpr (P.injective_nilradicalLangLinear hR z hz)
  have he := e.symm.measurableEmbedding.integrable_map_iff (μ := μ) (g := f ∘ e)
  simp only [Function.comp_def, Homeomorph.apply_symm_apply] at he
  simpa only [e, P.map_nilradicalLangHomeomorph_symm μ hR z hz,
    integrable_smul_measure (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top,
    Function.comp_def, P.nilradicalLangHomeomorph_apply] using he.symm

end Langlands.RealReductive.ParabolicPair
