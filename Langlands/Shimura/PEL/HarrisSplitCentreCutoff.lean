import Langlands.Shimura.PEL.HarrisKottwitzHaarScaling
import Langlands.Shimura.PEL.HarrisKottwitzIntegratedAction
import Langlands.Shimura.PEL.HarrisKottwitzSplitCentre
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Prod

/-! # Compactly supported tests on the full Harris real group

A cutoff of integral one in the positive split-centre coordinate turns
a test on the quotient into a compactly supported test on the real group.
Integration in the split-centre coordinate preserves the action on each
representation with the inverse central character. -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open Langlands.Shimura.ClozelRealPlace (IsBiFinite)
open scoped ContDiff TensorProduct Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.KottwitzReal

/-- The Borel measurable structure on the positive split centre. -/
instance positiveRealScalarsMeasurableSpace : MeasurableSpace positiveRealScalars :=
  borel _

instance positiveRealScalarsBorelSpace : BorelSpace positiveRealScalars := ⟨rfl⟩

private theorem continuous_positiveScalarValue :
    Continuous fun r : positiveRealScalars => (r.val : ℝ) :=
  Units.continuous_val.comp continuous_subtype_val

private theorem secondCountableTopology_positiveRealScalars :
    SecondCountableTopology positiveRealScalars := by
  have : SecondCountableTopology ℝˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  exact TopologicalSpace.Subtype.secondCountableTopology _

private def positiveRealScalarsHomeomorph : positiveRealScalars ≃ₜ Set.Ioi (0 : ℝ) where
  toFun r := ⟨r.val, r.property⟩
  invFun r := ⟨Units.mk0 r.val (ne_of_gt r.property), r.property⟩
  left_inv r := Subtype.ext (Units.ext rfl)
  right_inv r := Subtype.ext rfl
  continuous_toFun := continuous_positiveScalarValue.subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    rw [Units.continuous_iff]
    exact ⟨continuous_subtype_val, continuous_subtype_val.inv₀ (fun r => ne_of_gt r.property)⟩

private theorem locallyCompactSpace_positiveRealScalars :
    LocallyCompactSpace positiveRealScalars := by
  have : LocallyCompactSpace (Set.Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
  exact positiveRealScalarsHomeomorph.isOpenEmbedding.locallyCompactSpace

/-- The positive split centre admits Haar measure in its Borel structure. -/
theorem exists_isHaarMeasure_positiveRealScalars :
    ∃ η : Measure positiveRealScalars, IsHaarMeasure η := by
  have : LocallyCompactSpace positiveRealScalars := locallyCompactSpace_positiveRealScalars
  exact ⟨haar, inferInstance⟩

/-- A smooth cutoff in the positive scalar coordinate normalizes against any Haar measure. -/
theorem exists_splitCentreCutoff (η : Measure positiveRealScalars) [IsHaarMeasure η] :
    ∃ α : ℝ → ℂ, ContDiff ℝ ∞ α ∧
      HasCompactSupport (fun r : positiveRealScalars => α r.val) ∧
      (∫ r : positiveRealScalars, α r.val ∂η) = 1 := by
  let β : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let s : Set (Set.Ioi (0 : ℝ)) := Subtype.val ⁻¹' Metric.closedBall 1 β.rOut
  have hpos : Metric.closedBall (1 : ℝ) β.rOut ⊆ Set.Ioi (0 : ℝ) := by
    intro r hr
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hr
    change 0 < r
    change -(1 / 2 : ℝ) ≤ r - 1 ∧ r - 1 ≤ 1 / 2 at hr
    linarith [hr.1]
  have hs : IsCompact s := Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (by
    change IsCompact (Subtype.val '' (Subtype.val ⁻¹' Metric.closedBall (1 : ℝ) β.rOut :
      Set (Set.Ioi (0 : ℝ))))
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_eq_left.mpr hpos]
    exact isCompact_closedBall _ _)
  let β₀ : positiveRealScalars → ℝ := fun r => β r.val
  have hβ : HasCompactSupport β₀ := by
    apply HasCompactSupport.of_support_subset_isCompact
      (hs.image positiveRealScalarsHomeomorph.symm.continuous)
    intro r hr
    refine ⟨positiveRealScalarsHomeomorph r, ?_, positiveRealScalarsHomeomorph.symm_apply_apply r⟩
    change (r.val : ℝ) ∈ Metric.closedBall 1 β.rOut
    change (r.val : ℝ) ∈ Function.support β at hr
    exact Metric.ball_subset_closedBall (β.support_eq ▸ hr)
  have hβcon : Continuous β₀ :=
    (β.contDiff (n := ⊤)).continuous.comp continuous_positiveScalarValue
  have hβone : β₀ 1 ≠ 0 := by
    change β (1 : ℝ) ≠ 0
    exact (β.pos_of_mem_ball (Metric.mem_ball_self β.rOut_pos)).ne'
  let c := ∫ r, β₀ r ∂η
  have hc : 0 < c :=
    hβcon.integral_pos_of_hasCompactSupport_nonneg_nonzero hβ (fun _ => β.nonneg) hβone
  refine ⟨fun r => (↑(c⁻¹ * β r) : ℂ), ?_, ?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul β.contDiff)
  · exact hβ.comp_left (g := fun x : ℝ => (↑(c⁻¹ * x) : ℂ)) (by simp)
  · change (∫ r, (↑(c⁻¹ * β₀ r) : ℂ) ∂η) = 1
    rw [integral_complex_ofReal, integral_const_mul]
    change (↑(c⁻¹ * c) : ℂ) = 1
    rw [inv_mul_cancel₀ hc.ne', Complex.ofReal_one]

section SplitCentre

variable {A : Type*} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)

local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "B" => (ℝ ⊗[ℚ] A)

/-- The Borel measurable structure on the real similitude group. -/
instance realSimilitudeMeasurableSpace : MeasurableSpace G := borel _

instance realSimilitudeBorelSpace : BorelSpace G := ⟨rfl⟩

/-- The product Haar normalization on the full group for the selected scalar
and norm-one measures. -/
def splitCentreMeasure (η : Measure positiveRealScalars) (μ : Measure G₁) : Measure G :=
  Measure.map (splitCentreEquiv σ) (η.prod μ)

variable [Module.Finite ℚ A]

attribute [local instance] secondCountableTopology_positiveRealScalars
  secondCountableTopology_normOne locallyCompactSpace_normOne

theorem isHaarMeasure_splitCentreMeasure (η : Measure positiveRealScalars) (μ : Measure G₁)
    [IsHaarMeasure η] [IsHaarMeasure μ] : IsHaarMeasure (splitCentreMeasure σ η μ) := by
  change IsHaarMeasure (Measure.map (splitCentreContinuousEquiv σ) (η.prod μ))
  exact (splitCentreContinuousEquiv σ).isHaarMeasure_map _

variable {σ} {χ : Subgroup.center (AlgebraInvolution.Points σ ℝ) →* ℂˣ} (f : TestFunction σ χ)

omit [Module.Finite ℚ A] in
private theorem isSmoothReal_splitCentreCutoff (ℓ : B →ₗ[ℝ] ℝ) (hℓ : ℓ 1 = 1)
    {α : ℝ → ℂ} (hα : ContDiff ℝ ∞ α) :
    σ.IsSmoothReal (fun g => α (scale σ g : ℝ) * f.toFun g) := by
  intro d b g₀
  obtain ⟨Ω, F, hΩ, h₀, hF, hf⟩ := f.smooth d b g₀
  let t (y : Fin d → ℝ) := ℓ (b.symm y * (σ.baseChange ℝ) (b.symm y))
  let bil := ((LinearMap.mul ℝ B).compr₂ ℓ).compl₁₂ b.symm.toLinearMap
    ((σ.baseChange ℝ).linear.comp b.symm.toLinearMap)
  let T : (Fin d → ℝ) →L[ℝ] ((Fin d → ℝ) →L[ℝ] ℝ) :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp bil).toContinuousLinearMap
  have ht : ContDiff ℝ ∞ t := T.contDiff.clm_apply contDiff_id
  have htval (g : G) : t (b g.realElement) = (multiplier σ g : ℝ) := by
    have hg := ((σ.baseChange ℝ).mem_similitudes_iff g.val).mp g.property
    change g.realElement * (σ.baseChange ℝ) g.realElement = algebraMap ℝ B (multiplier σ g : ℝ) at hg
    change ℓ (b.symm (b g.realElement) * (σ.baseChange ℝ) (b.symm (b g.realElement))) = _
    rw [b.symm_apply_apply, hg, Algebra.algebraMap_eq_smul_one, map_smul, hℓ, smul_eq_mul, mul_one]
  let U := Ω ∩ {y | t y ≠ 0}
  have hU : IsOpen U := hΩ.inter (isOpen_ne_fun ht.continuous continuous_const)
  have hq : ContDiffOn ℝ ∞ (fun y => Real.sqrt |t y|) U :=
    (ht.contDiffOn.abs (fun _ hy => hy.2)).sqrt (fun _ hy => abs_ne_zero.mpr hy.2)
  refine ⟨U, fun y => α (Real.sqrt |t y|) * F y, hU,
    ⟨h₀, ?_⟩, (hα.comp_contDiffOn hq).mul (hF.mono Set.inter_subset_left), ?_⟩
  · change t (b g₀.realElement) ≠ 0
    rw [htval]
    exact (multiplier σ g₀).ne_zero
  · intro g hg
    change α (Real.sqrt |(multiplier σ g : ℝ)|) * f.toFun g =
      α (Real.sqrt |t (b g.realElement)|) * F (b g.realElement)
    rw [htval, hf g hg.1]

private theorem hasCompactSupport_splitCentreCutoff {α : ℝ → ℂ}
    (hα : HasCompactSupport (fun r : positiveRealScalars => α r.val)) :
    HasCompactSupport (fun g : G => α (scale σ g : ℝ) * f.toFun g) := by
  have : T2Space G := σ.points_t2Space ℝ
  let e := splitCentreContinuousEquiv σ
  apply HasCompactSupport.of_support_subset_isCompact
    ((hα.isCompact.prod f.compact.isCompact).image e.continuous)
  intro g hg
  let r : positiveRealScalars := ⟨scale σ g, scale_mem_positiveRealScalars σ g⟩
  let k := normalized σ g
  change α (scale σ g : ℝ) * f.toFun g ≠ 0 at hg
  have hr : α r.val ≠ 0 := by
    change α (scale σ g : ℝ) ≠ 0
    exact fun h => hg (by rw [h, zero_mul])
  have hk : f.toFun k.val ≠ 0 := by
    intro h
    have hz : f.toFun g = 0 := calc
      _ = f.toFun (scalarPoint σ r.val * k.val) :=
        congrArg f.toFun (scalarPoint_mul_normalized σ g).symm
      _ = 0 := by rw [f.equivariant, h, mul_zero]
    exact hg (by rw [hz, mul_zero])
  exact ⟨(r, k), ⟨subset_tsupport _ hr, subset_tsupport _ hk⟩, e.apply_symm_apply g⟩

omit [Module.Finite ℚ A] in
private theorem isBiFinite_splitCentreCutoff (α : ℝ → ℂ)
    (K : Subgroup G) (hK : K ≤ normOne σ) (hf : IsBiFinite K f.toFun) :
    IsBiFinite K (fun g => α (scale σ g : ℝ) * f.toFun g) := by
  let cut : (G → ℂ) →ₗ[ℂ] (G → ℂ) :=
    { toFun := fun F g => α (scale σ g : ℝ) * F g
      map_add' := fun F H => funext fun g => mul_add _ _ _
      map_smul' := fun c F => funext fun g => by
        change _ * (c * F g) = c * (_ * F g)
        rw [mul_left_comm] }
  let S := Submodule.span ℂ (Set.range fun k : K × K => fun g : G =>
    f.toFun (k.1.val * g * k.2.val))
  let : FiniteDimensional ℂ S := hf
  apply Submodule.finiteDimensional_of_le (S₂ := S.map cut)
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  refine Submodule.mem_map.mpr ⟨_, Submodule.subset_span (Set.mem_range_self k), ?_⟩
  funext g
  have h₁ := scale_normOne σ ⟨k.1.val, hK k.1.property⟩
  have h₂ := scale_normOne σ ⟨k.2.val, hK k.2.property⟩
  change scale σ k.1.val = 1 at h₁
  change scale σ k.2.val = 1 at h₂
  change α (scale σ g : ℝ) * f.toFun (k.1.val * g * k.2.val) =
    α (scale σ (k.1.val * g * k.2.val) : ℝ) * f.toFun (k.1.val * g * k.2.val)
  rw [scale_mul, scale_mul, h₁, h₂, one_mul, mul_one]

end SplitCentre

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

attribute [local instance] secondCountableTopology_positiveRealScalars
  locallyCompactSpace_positiveRealScalars secondCountableTopology_normOne locallyCompactSpace_normOne

private theorem integratedAction_splitCentreCutoff
    (η : Measure positiveRealScalars) (μ : Measure G₁) [IsHaarMeasure η] [IsHaarMeasure μ]
    {χ : Subgroup.center G →* ℂˣ} (f : TestFunction σ χ)
    {α : ℝ → ℂ} (hα : ContDiff ℝ ∞ α)
    (hαc : HasCompactSupport (fun r : positiveRealScalars => α r.val))
    (hαi : (∫ r : positiveRealScalars, α r.val ∂η) = 1)
    (P : RealRepresentation.{u,v,w,h} D C) (hχ : HasCentralCharacter σ P.linearAction χ⁻¹)
    (x : P.Space) :
    Integrable (fun g : G => (α (scale σ g : ℝ) * f.toFun g) • P.action g x)
      (splitCentreMeasure σ η μ) ∧
    (∫ g : G, (α (scale σ g : ℝ) * f.toFun g) • P.action g x ∂splitCentreMeasure σ η μ) =
      P.integratedTestFunction μ f x := by
  let : Module.Finite ℚ A := D.finite_rat
  let e := (splitCentreContinuousEquiv σ).toHomeomorph.toMeasurableEquiv
  let a : positiveRealScalars → ℂ := fun r => α r.val
  let v : G₁ → P.Space := fun k => f.toFun k.val • P.action k.val x
  let H : G → P.Space := fun g => (α (scale σ g : ℝ) * f.toFun g) • P.action g x
  have hH : H ∘ e = fun p => a p.1 • v p.2 := by
    funext p
    change (α (scale σ (scalarPoint σ p.1.val * p.2.val) : ℝ) *
      f.toFun (scalarPoint σ p.1.val * p.2.val)) • P.action (scalarPoint σ p.1.val * p.2.val) x =
      a p.1 • v p.2
    rw [scale_mul, scale_scalarPoint, scale_normOne, mul_one, mul_smul,
      testFunction_action_scalar_mul D C P f hχ]
  have ha : Integrable a η :=
    (hα.continuous.comp continuous_positiveScalarValue).integrable_of_hasCompactSupport hαc
  have hv : Integrable v μ := integrable_testFunction_action D C P μ f x
  change Integrable H (Measure.map e (η.prod μ)) ∧
    (∫ g, H g ∂Measure.map e (η.prod μ)) = P.integratedTestFunction μ f x
  refine ⟨(integrable_map_equiv e H).mpr (hH.symm ▸ ha.smul_prod hv), ?_⟩
  calc
    _ = ∫ p, (H ∘ e) p ∂η.prod μ := integral_map_equiv e H
    _ = (∫ r, a r ∂η) • ∫ k, v k ∂μ := by rw [hH, integral_prod_smul]
    _ = P.integratedTestFunction μ f x := by
      rw [hαi, one_smul]
      rfl

/-- A test on the split-centre quotient can be replaced by a smooth compactly
supported function on the full group with the same integrated action on every
representation of the inverse central character. The replacement preserves
two-sided finiteness for subgroups of the norm-one group. -/
def HarrisSplitCentreCutoffStatement : Prop :=
  ∀ (η : Measure positiveRealScalars) (μ : Measure G₁) [IsHaarMeasure η] [IsHaarMeasure μ]
    (χ : Subgroup.center G →* ℂˣ) (f : TestFunction σ χ),
    IsHaarMeasure (splitCentreMeasure σ η μ) ∧
    ∃ φ : G → ℂ, AlgebraInvolution.IsSmoothReal σ φ ∧ HasCompactSupport φ ∧
      (∀ K : Subgroup G, K ≤ normOne σ → IsBiFinite K f.toFun → IsBiFinite K φ) ∧
      ∀ (P : RealRepresentation.{u,v,w,h} D C), HasCentralCharacter σ P.linearAction χ⁻¹ →
        ∀ x : P.Space, Integrable (fun g : G => φ g • P.action g x) (splitCentreMeasure σ η μ) ∧
          (∫ g : G, φ g • P.action g x ∂splitCentreMeasure σ η μ) = P.integratedTestFunction μ f x

theorem harrisSplitCentreCutoff : HarrisSplitCentreCutoffStatement.{u,v,w,h} D C := by
  intro η μ _ _ χ f
  let : Module.Finite ℚ A := D.finite_rat
  refine ⟨isHaarMeasure_splitCentreMeasure σ η μ, ?_⟩
  obtain ⟨α, hα, hαc, hαi⟩ := exists_splitCentreCutoff η
  let i : Fin n := ⟨0, Nat.zero_lt_of_lt D.rank_gt_one⟩
  let ℓ : (ℝ ⊗[ℚ] A) →ₗ[ℝ] ℝ :=
    { toFun := fun y => (D.realMatrixEquiv C y C.distinguished i i).re
      map_add' := fun y z => by simp only [map_add, Pi.add_apply, Matrix.add_apply, Complex.add_re]
      map_smul' := fun r y => by
        simp only [map_smul, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply,
          Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          smul_eq_mul] }
  have hℓ : ℓ 1 = 1 := by
    change (D.realMatrixEquiv C 1 C.distinguished i i).re = 1
    rw [map_one, Pi.one_apply, Matrix.one_apply_eq, Complex.one_re]
  refine ⟨fun g => α (scale σ g : ℝ) * f.toFun g, ?_, ?_, ?_, ?_⟩
  · exact isSmoothReal_splitCentreCutoff f ℓ hℓ (α := α) hα
  · exact hasCompactSupport_splitCentreCutoff f (α := α) hαc
  · exact isBiFinite_splitCentreCutoff f α
  · exact integratedAction_splitCentreCutoff D C η μ f (α := α) hα hαc hαi

end Langlands.Shimura.KottwitzReal
