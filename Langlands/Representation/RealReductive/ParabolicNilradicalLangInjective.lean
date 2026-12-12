import Langlands.Representation.RealReductive.ParabolicNilradicalLangHaar

/-! # The nilradical Lang map of a Levi element with injective differential -/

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

private theorem toUnits_mem_leviUnits (z : P.leviSubgroup) :
    R.toUnits (z : G) ∈ P.leviUnits :=
  P.toUnits_mem_leviUnits_iff.mpr z.property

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

private def nilradicalLangContinuousLinearEquiv (z : P.leviSubgroup)
    (hinj : Injective (P.nilradicalLangLinear z)) : P.nilradical ≃L[ℝ] P.nilradical :=
  (LinearEquiv.ofInjectiveEndo (P.nilradicalLangLinear z)
    (hinj)).toContinuousLinearEquiv

private theorem hasFDerivAt_nilradicalLangCoordinates_equiv (z : P.leviSubgroup)
    (hinj : Injective (P.nilradicalLangLinear z)) :
    HasFDerivAt (P.nilradicalLangCoordinates z)
      (P.nilradicalLangContinuousLinearEquiv z hinj : P.nilradical →L[ℝ] P.nilradical) 0 :=
  P.hasFDerivAt_nilradicalLangCoordinates z

private def nilradicalLangLocalHomeomorph (z : P.leviSubgroup)
    (hinj : Injective (P.nilradicalLangLinear z)) :
    OpenPartialHomeomorph P.nilradical P.nilradical :=
  (P.contDiff_nilradicalLangCoordinates z).contDiffAt.toOpenPartialHomeomorph
    (P.nilradicalLangCoordinates z) (P.hasFDerivAt_nilradicalLangCoordinates_equiv z hinj) (by simp)

private theorem nilradicalLangLocalHomeomorph_apply (z : P.leviSubgroup)
    (hinj : Injective (P.nilradicalLangLinear z)) (X : P.nilradical) :
    P.nilradicalLangLocalHomeomorph z hinj X = P.nilradicalLangCoordinates z X :=
  rfl

private theorem zero_mem_nilradicalLangLocalHomeomorph_source (z : P.leviSubgroup)
    (hinj : Injective (P.nilradicalLangLinear z)) :
    0 ∈ (P.nilradicalLangLocalHomeomorph z hinj).source :=
  (P.contDiff_nilradicalLangCoordinates z).contDiffAt.mem_toOpenPartialHomeomorph_source
    (P.hasFDerivAt_nilradicalLangCoordinates_equiv z hinj) (by simp)

private theorem contDiffAt_nilradicalLangLocalHomeomorph_symm_zero (z : P.leviSubgroup)
    (hinj : Injective (P.nilradicalLangLinear z)) :
    ContDiffAt ℝ ∞ (P.nilradicalLangLocalHomeomorph z hinj).symm 0 := by
  rw [← P.nilradicalLangCoordinates_zero z]
  exact (P.contDiff_nilradicalLangCoordinates z).contDiffAt.to_localInverse
    (P.hasFDerivAt_nilradicalLangCoordinates_equiv z hinj) (by simp)

/-- When `Ad(z⁻¹) - 1` is injective on the nilradical, local inversion at the identity and
contraction by the split element make the Lang map bijective in exponential coordinates. -/
theorem bijective_nilradicalLangCoordinates_of_injective (z : P.leviSubgroup)
    (hinj : Injective (P.nilradicalLangLinear z)) :
    Bijective (P.nilradicalLangCoordinates z) := by
  let e := P.nilradicalLangLocalHomeomorph z hinj
  have h0 := P.zero_mem_nilradicalLangLocalHomeomorph_source z hinj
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

private def nilradicalLangCoordinateEquiv (z : P.leviSubgroup)
    (hinj : Injective (P.nilradicalLangLinear z)) : P.nilradical ≃ P.nilradical :=
  Equiv.ofBijective _ (P.bijective_nilradicalLangCoordinates_of_injective z hinj)

private theorem contDiff_nilradicalTranslateCoordinates (n m : P.nilradicalSubgroup) :
    ContDiff ℝ ∞ (fun X => P.nilradicalExpHomeomorph.symm
      (n * P.nilradicalExpHomeomorph X * m)) := by
  apply P.contDiff_nilradicalLog_comp
  simp only [Subgroup.coe_mul, map_mul, Units.val_mul]
  exact (contDiff_const.mul P.contDiff_toUnits_nilradicalExpHomeomorph).mul contDiff_const

private theorem contDiff_nilradicalLangCoordinateEquiv_symm (z : P.leviSubgroup)
    (hinj : Injective (P.nilradicalLangLinear z)) :
    ContDiff ℝ ∞ (P.nilradicalLangCoordinateEquiv z hinj).symm := by
  let e := P.nilradicalExpHomeomorph
  let L := P.nilradicalLangCoordinateEquiv z hinj
  let p := P.nilradicalLangLocalHomeomorph z hinj
  have hp0 : 0 ∈ p.target := by
    simpa only [p, P.nilradicalLangLocalHomeomorph_apply, P.nilradicalLangCoordinates_zero] using
      p.map_source (P.zero_mem_nilradicalLangLocalHomeomorph_source z hinj)
  have hL0 : ContDiffAt ℝ ∞ L.symm 0 := by
    refine (P.contDiffAt_nilradicalLangLocalHomeomorph_symm_zero z hinj).congr_of_eventuallyEq ?_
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

/-- The Lang map `u ↦ z⁻¹ u z u⁻¹` of a Levi element `z` for which `Ad(z⁻¹) - 1` is injective on
the nilradical, as a homeomorphism of the nilradical subgroup. -/
def nilradicalLangHomeomorphOfInjective (z : P.leviSubgroup)
    (hinj : Injective (P.nilradicalLangLinear z)) :
    P.nilradicalSubgroup ≃ₜ P.nilradicalSubgroup :=
  P.nilradicalExpHomeomorph.symm.trans <| Homeomorph.trans
    { toEquiv := P.nilradicalLangCoordinateEquiv z hinj
      continuous_toFun := (P.contDiff_nilradicalLangCoordinates z).continuous
      continuous_invFun := (P.contDiff_nilradicalLangCoordinateEquiv_symm z hinj).continuous }
    P.nilradicalExpHomeomorph

@[simp] theorem nilradicalLangHomeomorphOfInjective_apply (z : P.leviSubgroup)
    (hinj : Injective (P.nilradicalLangLinear z)) (n : P.nilradicalSubgroup) :
    P.nilradicalLangHomeomorphOfInjective z hinj n = P.nilradicalLangMap z n := by
  simp [nilradicalLangHomeomorphOfInjective, nilradicalLangCoordinateEquiv,
    nilradicalLangCoordinates]

local notation "N" => P.nilradicalSubgroup

private local instance : LocallyCompactSpace N :=
  P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance

private local instance : SecondCountableTopology N :=
  P.nilradicalExpHomeomorph.symm.secondCountableTopology

private theorem map_nilradicalLangHomeomorphOfInjective_symm_eq_smul [MeasurableSpace N]
    [BorelSpace N]
    (μ : Measure N) [IsHaarMeasure μ] (z : P.leviSubgroup)
    (hinj : Injective (P.nilradicalLangLinear z)) :
    ∃ c : ℝ≥0, μ.map (P.nilradicalLangHomeomorphOfInjective z hinj).symm = c • μ := by
  let e := P.nilradicalLangHomeomorphOfInjective z hinj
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
        P.nilradicalLangHomeomorphOfInjective_apply z hinj _, P.nilradicalLangMap_mul]
      rw [← P.nilradicalLangHomeomorphOfInjective_apply z hinj, e.apply_symm_apply]
    rw [show μ' = μ.map e.symm from rfl,
      map_map (measurable_const_mul _) e.symm.continuous.measurable,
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

/-- When `Ad(z⁻¹) - 1` is injective on the nilradical, substituting the Lang map multiplies Haar
measure in its source by the absolute determinant of `Ad(z⁻¹) - 1` on the nilradical. -/
theorem map_nilradicalLangHomeomorphOfInjective_symm [MeasurableSpace N] [BorelSpace N]
    (μ : Measure N) [IsHaarMeasure μ] (z : P.leviSubgroup)
    (hinj : Injective (P.nilradicalLangLinear z)) :
    μ.map (P.nilradicalLangHomeomorphOfInjective z hinj).symm =
      ENNReal.ofReal (P.nilradicalLangJacobian z) • μ := by
  let e := P.nilradicalLangHomeomorphOfInjective z hinj
  obtain ⟨c, hc⟩ := P.map_nilradicalLangHomeomorphOfInjective_symm_eq_smul μ z hinj
  let b := Module.finBasis ℝ P.nilradical
  let B := b.equivFun.toContinuousLinearEquiv
  let A := B.symm.toHomeomorph.trans P.nilradicalExpHomeomorph
  let φ := B ∘ P.nilradicalLangCoordinates z ∘ B.symm
  have hφ : ContDiff ℝ 1 φ :=
    B.contDiff.comp
      (((P.contDiff_nilradicalLangCoordinates z).of_le (by simp)).comp B.symm.contDiff)
  have hφ₀ : φ 0 = 0 := by simp [φ]
  have hAφ : (A : _ → N) ∘ φ = e ∘ A := by
    funext v
    change P.nilradicalExpHomeomorph (B.symm (B (P.nilradicalLangCoordinates z (B.symm v)))) = _
    rw [B.symm_apply_apply, nilradicalLangCoordinates, Homeomorph.apply_symm_apply]
    exact (P.nilradicalLangHomeomorphOfInjective_apply z hinj _).symm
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

/-- Substitution by the nilradical Lang map for nonnegative integrals, when `Ad(z⁻¹) - 1` is
injective on the nilradical. -/
theorem lintegral_nilradicalLangSubstitution_of_injective [MeasurableSpace N] [BorelSpace N]
    (μ : Measure N) [IsHaarMeasure μ] (z : P.leviSubgroup)
    (hinj : Injective (P.nilradicalLangLinear z)) (f : N → ℝ≥0∞) :
    (∫⁻ n, f n ∂μ) = ENNReal.ofReal (P.nilradicalLangJacobian z) *
      ∫⁻ u, f (P.nilradicalLangMap z u) ∂μ := by
  let e := P.nilradicalLangHomeomorphOfInjective z hinj
  have he := e.symm.measurableEmbedding.lintegral_map (μ := μ) (f ∘ e)
  simp only [Function.comp_apply, Homeomorph.apply_symm_apply] at he
  simpa only [e, P.map_nilradicalLangHomeomorphOfInjective_symm μ z hinj, lintegral_smul_measure,
    smul_eq_mul, P.nilradicalLangHomeomorphOfInjective_apply] using he.symm

/-- Substitution by the nilradical Lang map for Bochner integrals, when `Ad(z⁻¹) - 1` is
injective on the nilradical. -/
theorem integral_nilradicalLangSubstitution_of_injective [MeasurableSpace N] [BorelSpace N]
    (μ : Measure N) [IsHaarMeasure μ] (z : P.leviSubgroup)
    (hinj : Injective (P.nilradicalLangLinear z)) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : N → E) :
    (∫ n, f n ∂μ) = P.nilradicalLangJacobian z •
      ∫ u, f (P.nilradicalLangMap z u) ∂μ := by
  let e := P.nilradicalLangHomeomorphOfInjective z hinj
  have he := e.symm.measurableEmbedding.integral_map (μ := μ) (f ∘ e)
  simp only [Function.comp_apply, Homeomorph.apply_symm_apply] at he
  simpa only [e, P.map_nilradicalLangHomeomorphOfInjective_symm μ z hinj, integral_smul_measure,
    ENNReal.toReal_ofReal (show 0 ≤ P.nilradicalLangJacobian z from abs_nonneg _),
    P.nilradicalLangHomeomorphOfInjective_apply] using he.symm

/-- The nilradical Lang substitution preserves integrability when `Ad(z⁻¹) - 1` is injective on
the nilradical. -/
theorem integrable_nilradicalLangSubstitution_of_injective_iff [MeasurableSpace N]
    [BorelSpace N]
    (μ : Measure N) [IsHaarMeasure μ] (z : P.leviSubgroup)
    (hinj : Injective (P.nilradicalLangLinear z)) {E : Type*} [NormedAddCommGroup E]
    (f : N → E) :
    Integrable f μ ↔ Integrable (f ∘ P.nilradicalLangMap z) μ := by
  let e := P.nilradicalLangHomeomorphOfInjective z hinj
  have hd : 0 < P.nilradicalLangJacobian z := by
    rw [nilradicalLangJacobian, abs_pos, ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff]
    exact LinearMap.ker_eq_bot.mpr (hinj)
  have he := e.symm.measurableEmbedding.integrable_map_iff (μ := μ) (g := f ∘ e)
  simp only [Function.comp_def, Homeomorph.apply_symm_apply] at he
  simpa only [e, P.map_nilradicalLangHomeomorphOfInjective_symm μ z hinj,
    integrable_smul_measure (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top,
    Function.comp_def, P.nilradicalLangHomeomorphOfInjective_apply] using he.symm


end Langlands.RealReductive.ParabolicPair
