import Langlands.Shimura.PEL.HarrisRegularPseudoCoefficientReduction
import Langlands.Shimura.PEL.HarrisKottwitzIntegratedAction
import Langlands.Shimura.PEL.HarrisKottwitzTemperedTrace
import Mathlib.MeasureTheory.Group.Integral

/-!
# Norm-one character density and regular orbital integrals

The positive split centre determines the multiplier level of a test function.
On the norm-one group, translation by central elements kills the traces of
representations with a mismatched central character. These facts reduce
vanishing of regular orbital integrals to pointwise tempered-character density.
-/

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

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

/-- On the tests with positive split-centre character `χ`, the tempered trace
functions with inverse positive split-centre character generate a span whose
pointwise closure contains each regular norm-one orbital integral. -/
def HarrisNormOneTemperedOrbitalDensityStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  ∀ (χ : Subgroup.center G →* ℂˣ), Continuous χ →
  ∀ (μ : Measure G₁), IsHaarMeasure μ →
  ∀ (γ : G), IsRegularSemisimple D C γ →
  ∀ (c : ℝ) (O : OrbitalMeasures D C μ γ c),
    (fun f : TestFunction σ χ =>
      orbitalIntegral (normalized σ γ) O.quotient (fun g : G₁ => f.toFun g.val)) ∈
        closure (Submodule.span ℂ {θ : TestFunction σ χ → ℂ |
          ∃ (P : RealRepresentation.{u,v,w,h} D C) (ξ : Subgroup.center G →* ℂˣ),
            P.IsTempered μ ∧ HasCentralCharacter σ P.linearAction ξ ∧
              (∀ r : positiveRealScalars,
                ξ (scalarCentral σ r.val) = (χ⁻¹) (scalarCentral σ r.val)) ∧
              ∀ f : TestFunction σ χ, P.HasTrace μ f.toFun (θ f)} : Set _)

/-- Norm-one tempered-character density implies determination of regular orbital
integrals by the traces with the prescribed full central character. -/
def HarrisTemperedTraceRegularOrbitalReductionStatement : Prop :=
  HarrisNormOneTemperedOrbitalDensityStatement.{u,v,w,h} D C →
    HarrisTemperedTraceRegularOrbitalStatement.{u,v,w,h} D C

omit [IsScalarTower E F A] in
private theorem continuous_of_centrallyCovariant [Module.Finite ℚ A]
    {χ : Subgroup.center G →* ℂˣ} {f : TestFunction σ χ} (hcov : IsCentrallyCovariant D f)
    {g₀ : G} (hg₀ : f.toFun g₀ ≠ 0) : Continuous χ := by
  have heq (z : Subgroup.center G) : (χ z : ℂ) = f.toFun (z.val * g₀) / f.toFun g₀ :=
    (eq_div_iff hg₀).2 (hcov z g₀).symm
  have hc : Continuous fun z : Subgroup.center G => (χ z : ℂ) := by
    simp only [heq]
    exact ((continuous_of_isSmoothReal σ f.smooth).comp
      (continuous_subtype_val.mul continuous_const)).div_const _
  rw [Units.continuous_iff]
  refine ⟨hc, ?_⟩
  simp only [Units.val_inv_eq_inv_val]
  exact hc.inv₀ (fun z => (χ z).ne_zero)

omit [IsScalarTower E F A] in
private theorem eq_of_eq_on_normOne
    {ξ ψ : Subgroup.center G →* ℂˣ}
    (hs : ∀ r : positiveRealScalars, ξ (scalarCentral σ r.val) = ψ (scalarCentral σ r.val))
    (h₁ : ∀ z : Subgroup.center G, z.val ∈ normOne σ → ξ z = ψ z) : ξ = ψ := by
  apply MonoidHom.ext
  intro z
  let r : positiveRealScalars := ⟨scale σ z.val, scale_mem_positiveRealScalars σ z.val⟩
  let a := scalarCentral σ r.val
  let z₁ := a⁻¹ * z
  have hz₁ : z₁.val ∈ normOne σ := (normalized σ z.val).property
  have hz : a * z₁ = z := mul_inv_cancel_left _ _
  calc
    ξ z = ξ a * ξ z₁ := (congrArg ξ hz).symm.trans (map_mul ξ a z₁)
    _ = ψ a * ψ z₁ := congrArg₂ (· * ·) (hs r) (h₁ z₁ hz₁)
    _ = ψ z := (map_mul ψ a z₁).symm.trans (congrArg ψ hz)

private theorem hasTrace_eq_zero_of_central_mismatch [Module.Finite ℚ A]
    {χ ξ : Subgroup.center G →* ℂˣ}
    {f : TestFunction σ χ} (hcov : IsCentrallyCovariant D f)
    {P : RealRepresentation.{u,v,w,h} D C} (hξ : HasCentralCharacter σ P.linearAction ξ)
    {μ : Measure G₁} [IsHaarMeasure μ] {t : ℂ} (ht : P.HasTrace μ f.toFun t)
    (z : Subgroup.center G) (hz : z.val ∈ normOne σ) (hne : ξ z ≠ (χ⁻¹) z) : t = 0 := by
  obtain ⟨T, _, hT, hx⟩ := ht
  let _ : MeasurableMul G₁ :=
    ⟨fun _ => (continuous_const.mul continuous_id).measurable,
      fun _ => (continuous_id.mul continuous_const).measurable⟩
  let b : G₁ := ⟨z.val, hz⟩
  let d : ℂ := (χ z : ℂ) * (ξ z : ℂ)
  have hd : d ≠ 1 := by
    intro he
    have hu : χ z * ξ z = 1 := Units.ext he
    apply hne
    change ξ z = (χ z)⁻¹
    calc
      ξ z = (χ z)⁻¹ * (χ z * ξ z) := (inv_mul_cancel_left _ _).symm
      _ = (χ z)⁻¹ := by rw [hu, mul_one]
  have hzero : T = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    change T x = 0
    let k (g : G₁) := f.toFun g.val • P.action g.val x
    have hk (g : G₁) : k (b * g) = d • k g := by
      change f.toFun (z.val * g.val) • P.action (z.val * g.val) x = _
      rw [hcov z g.val, map_mul, mul_apply_eq_comp]
      have hact : P.action z.val (P.action g.val x) =
          (ξ z : ℂ) • P.action g.val x := hξ z _
      rw [hact]
      simp only [d, k, smul_smul]
      rw [mul_right_comm (χ z : ℂ) (f.toFun g.val) (ξ z : ℂ)]
    have hTx : T x = d • T x := by
      calc
        T x = ∫ g : G₁, k g ∂μ := (hx x).2
        _ = ∫ g : G₁, k (b * g) ∂μ := (integral_mul_left_eq_self k b).symm
        _ = d • T x := by
          simp_rw [hk]
          rw [integral_smul]
          exact congrArg (d • ·) (hx x).2.symm
    have hz' : (d - 1) • T x = 0 := by rw [sub_smul, one_smul, ← hTx, sub_self]
    exact (smul_eq_zero.mp hz').resolve_left (sub_ne_zero.mpr hd)
  rw [← hT, hzero, operatorTrace_zero]

theorem harrisTemperedTraceRegularOrbitalReduction :
    HarrisTemperedTraceRegularOrbitalReductionStatement.{u,v,w,h} D C := by
  intro hDensity
  let _ : Module.Finite ℚ A := D.finite_rat
  intro χ μ hμ f hcov htrace γ hγ c O
  let _ := hμ
  have hzero : orbitalIntegral (normalized σ γ) O.quotient (fun g : G₁ => f.toFun g.val) = 0 := by
    by_cases hf : ∃ g : G, f.toFun g ≠ 0
    · obtain ⟨g, hg⟩ := hf
      have hχ := continuous_of_centrallyCovariant D hcov hg
      have hdense := hDensity χ hχ μ hμ γ hγ c O
      let ev : (TestFunction σ χ → ℂ) →ₗ[ℂ] ℂ :=
        { toFun := fun θ => θ f
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hclosed : IsClosed (LinearMap.ker ev : Set (TestFunction σ χ → ℂ)) :=
        isClosed_eq (continuous_apply f) continuous_const
      refine closure_minimal (Submodule.span_le.2 ?_) hclosed hdense
      rintro θ ⟨P, ξ, hP, hξ, hsplit, hθ⟩
      change θ f = 0
      by_cases he : ξ = χ⁻¹
      · exact RealRepresentation.hasTrace_unique (hθ f) (htrace P (he ▸ hξ) hP)
      · have hmismatch : ∃ z : Subgroup.center G, z.val ∈ normOne σ ∧ ξ z ≠ (χ⁻¹) z := by
          by_contra! h
          exact he (eq_of_eq_on_normOne D hsplit h)
        obtain ⟨z, hz, hne⟩ := hmismatch
        exact hasTrace_eq_zero_of_central_mismatch D C hcov hξ (hθ f) z hz hne
    · push Not at hf
      have hfun :
          twistedOrbitFunction (MonoidHom.id G₁) (normalized σ γ)
            (fun g : G₁ => f.toFun g.val) = fun _ => 0 :=
        funext fun q => Quotient.inductionOn q fun _ => hf _
      rw [orbitalIntegral, twistedOrbitalIntegral, hfun, integral_zero]
  let r : positiveRealScalars := ⟨scale σ γ, scale_mem_positiveRealScalars σ γ⟩
  let d : ℂ := (χ (scalarCentral σ r.val) : ℂ)
  have hfun (q : orbitalQuotient D γ) :
      twistedOrbitFunction (MonoidHom.id G₁) (normalized σ γ) (orbitalTest D γ f.toFun) q =
        d • twistedOrbitFunction (MonoidHom.id G₁) (normalized σ γ)
          (fun g : G₁ => f.toFun g.val) q :=
    Quotient.inductionOn q fun x => f.equivariant r (x⁻¹ * normalized σ γ * x).val
  rw [orbitalIntegral, twistedOrbitalIntegral]
  simp_rw [hfun]
  rw [integral_smul]
  change d • orbitalIntegral (normalized σ γ) O.quotient (fun g : G₁ => f.toFun g.val) = 0
  rw [hzero, smul_zero]

end Langlands.Shimura.KottwitzReal
