import Langlands.Shimura.PEL.HarrisPseudoCoefficientExistenceReduction
import Langlands.Shimura.PEL.HarrisNormOneTemperedUniverse
import Langlands.Shimura.PEL.HarrisKottwitzClosedOrbits
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerHaar
import Langlands.Analysis.PointwiseSpanClosure

/-!
# Fixed-measure tempered density from separation by tempered traces

The trace functions and the regular orbital integrals are linear in the test.
By the closure criterion for the topology of pointwise convergence, the
fixed-measure density statement therefore follows from the separation of regular
orbital integrals by tempered traces: a split-centre covariant test all of whose
tempered traces vanish has vanishing regular orbital integrals.
-/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open Langlands.Analysis.OperatorIdeals Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CompactlySupported

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

section Tests

variable {A : Type w} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)

/-- A finite linear combination of split-centre covariant tests. -/
def TestFunction.combination {χ : Subgroup.center (σ.Points ℝ) →* ℂˣ}
    (a : TestFunction σ χ →₀ ℂ) : TestFunction σ χ where
  toFun := a.sum fun f c => c • f.toFun
  smooth := by
    unfold Finsupp.sum
    refine Finset.sum_induction _ (fun F => σ.IsSmoothReal F)
      (fun _ _ h₁ h₂ => h₁.add h₂) (AlgebraInvolution.isSmoothReal_const 0) ?_
    intro f _
    exact f.smooth.const_smul _
  compact := by
    have heq : (fun g : normOne σ => (a.sum fun f c => c • f.toFun) (g : σ.Points ℝ)) =
        a.sum fun f c => c • fun g : normOne σ => f.toFun g := by
      ext g
      simp [Finsupp.sum, Finset.sum_apply]
    rw [heq]
    unfold Finsupp.sum
    refine Finset.sum_induction _ HasCompactSupport (fun _ _ h₁ h₂ => h₁.add h₂)
      HasCompactSupport.zero ?_
    intro f _
    exact f.compact.smul_left (f := fun _ => a f)
  equivariant r g := by
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [f.equivariant r g]
    ring

theorem TestFunction.combination_toFun {χ : Subgroup.center (σ.Points ℝ) →* ℂˣ}
    (a : TestFunction σ χ →₀ ℂ) :
    (TestFunction.combination σ a).toFun = a.sum fun f c => c • f.toFun :=
  rfl

end Tests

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

namespace RealRepresentation

variable {D C}

theorem hasTrace_zero (P : RealRepresentation.{u,v,w,h} D C) (μ : Measure G₁) :
    P.HasTrace μ 0 0 := by
  refine ⟨0, isTraceClass_zero, operatorTrace_zero, fun x => ?_⟩
  simp

theorem HasTrace.add {P : RealRepresentation.{u,v,w,h} D C} {μ : Measure G₁}
    {f₁ f₂ : G → ℂ} {z₁ z₂ : ℂ} (h₁ : P.HasTrace μ f₁ z₁) (h₂ : P.HasTrace μ f₂ z₂) :
    P.HasTrace μ (f₁ + f₂) (z₁ + z₂) := by
  obtain ⟨T₁, hT₁, ht₁, hx₁⟩ := h₁
  obtain ⟨T₂, hT₂, ht₂, hx₂⟩ := h₂
  refine ⟨T₁ + T₂, isTraceClass_add T₁ T₂ hT₁ hT₂, ?_, fun x => ?_⟩
  · rw [operatorTrace_add T₁ T₂ hT₁ hT₂, ht₁, ht₂]
  · have hfun (g : G₁) :
        (f₁ + f₂) g • P.action g x = f₁ g • P.action g x + f₂ g • P.action g x := by
      simp [add_smul]
    simp_rw [hfun]
    refine ⟨(hx₁ x).1.add (hx₂ x).1, ?_⟩
    rw [integral_add (hx₁ x).1 (hx₂ x).1, ← (hx₁ x).2, ← (hx₂ x).2]
    rfl

theorem HasTrace.finsupp_sum {P : RealRepresentation.{u,v,w,h} D C} {μ : Measure G₁}
    {ι : Type*} {g : ι → G → ℂ} {t : ι → ℂ} (hg : ∀ i, P.HasTrace μ (g i) (t i))
    (a : ι →₀ ℂ) :
    P.HasTrace μ (a.sum fun i c => c • g i) (a.sum fun i c => c * t i) := by
  classical
  unfold Finsupp.sum
  induction a.support using Finset.induction_on with
  | empty => simpa using P.hasTrace_zero μ
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ((hg i).const_smul _).add ih

end RealRepresentation

/-- Each tempered trace function is linear on finite combinations of tests. -/
theorem normOneTemperedTraceFunctions_combination {χ : Subgroup.center G →* ℂˣ}
    {μ : Measure G₁} {θ : TestFunction σ χ → ℂ}
    (hθ : θ ∈ normOneTemperedTraceFunctions.{u,v,w,h} D C χ μ) (a : TestFunction σ χ →₀ ℂ) :
    θ (TestFunction.combination σ a) = a.sum fun f c => c * θ f := by
  obtain ⟨P, _, _, _, _, hP⟩ := hθ
  exact RealRepresentation.hasTrace_unique (hP _)
    (RealRepresentation.HasTrace.finsupp_sum (fun f => hP f) a)

/-- The orbital integral at a semisimple point is linear on finite combinations of tests. -/
theorem orbitalIntegral_combination [Module.Finite ℚ A] {χ : Subgroup.center G →* ℂˣ}
    {μ : Measure G₁} {c : ℝ}
    (γ : G) (hγ : IsSemisimple D C γ) (O : OrbitalMeasures D C μ γ c)
    (a : TestFunction σ χ →₀ ℂ) :
    orbitalIntegral (normalized σ γ) O.quotient
        (fun g : G₁ => (TestFunction.combination σ a).toFun g.val) =
      a.sum fun f c => c * orbitalIntegral (normalized σ γ) O.quotient
        (fun g : G₁ => f.toFun g.val) := by
  let eval (f : TestFunction σ χ) := twistedOrbitFunction (MonoidHom.id G₁)
    (normalized σ γ) (fun g : G₁ => f.toFun g.val)
  let r : positiveRealScalars := ⟨scale σ γ, scale_mem_positiveRealScalars σ γ⟩
  let z : ℂˣ := χ (scalarCentral σ r.val)
  have hi (f : TestFunction σ χ) : Integrable (eval f) O.quotient := by
    have hscale : twistedOrbitFunction (MonoidHom.id G₁) (normalized σ γ)
        (orbitalTest D γ f.toFun) = fun q => (z : ℂ) • eval f q := by
      funext q
      induction q using Quotient.inductionOn with
      | h x => exact f.equivariant r _
    have hf := integrable_orbitalTest_of_isSemisimple D C f γ hγ O
    rw [hscale] at hf
    have hcancel : ((z⁻¹ : ℂˣ) : ℂ) • (fun q => (z : ℂ) • eval f q) = eval f := by
      funext q
      change ((z⁻¹ : ℂˣ) : ℂ) • ((z : ℂ) • eval f q) = eval f q
      rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    rw [← hcancel]
    exact hf.smul ((z⁻¹ : ℂˣ) : ℂ)
  have hsum : eval (TestFunction.combination σ a) =
      fun q => a.sum fun f c => c • eval f q := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      simp only [eval, twistedOrbitFunction_mk, TestFunction.combination_toFun, Finsupp.sum,
        Finset.sum_apply, Pi.smul_apply]
  change (∫ q, eval (TestFunction.combination σ a) q ∂O.quotient) =
    a.sum fun f c => c * ∫ q, eval f q ∂O.quotient
  rw [hsum]
  simp only [Finsupp.sum, smul_eq_mul]
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul _)]
  simp only [integral_const_mul]

/-- Separation of one regular orbital integral by tempered traces gives its
membership in the pointwise closure of the span of the tempered traces. -/
theorem NormOneOrbitalInTemperedTraceClosure.of_separation [Module.Finite ℚ A]
    (χ : Subgroup.center G →* ℂˣ)
    {μ : Measure G₁} {c : ℝ} (γ : G) (hγ : IsSemisimple D C γ) (O : OrbitalMeasures D C μ γ c)
    (separation : ∀ f : TestFunction σ χ,
      (∀ θ ∈ normOneTemperedTraceFunctions.{u,v,w,h} D C χ μ, θ f = 0) →
        orbitalIntegral (normalized σ γ) O.quotient (fun g : G₁ => f.toFun g.val) = 0) :
    NormOneOrbitalInTemperedTraceClosure.{u,v,w,h} D C χ μ γ O.quotient := by
  unfold NormOneOrbitalInTemperedTraceClosure
  rw [Langlands.Analysis.mem_closure_span_iff_finsupp]
  intro a ha
  rw [← orbitalIntegral_combination D C γ hγ O a]
  refine separation _ fun θ hθ => ?_
  rw [normOneTemperedTraceFunctions_combination D C hθ a]
  exact ha θ hθ

/-- Separation of regular orbital integrals by tempered traces realized on small
Hilbert spaces: for every Haar measure on the norm-one group, every regular point,
every choice of orbital measures and every continuous central character, a
split-centre covariant test all of whose tempered traces vanish has vanishing
orbital integral at the normalized regular point. -/
def HarrisNormOneTemperedOrbitalSeparation : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  ∀ (μ : Measure G₁), IsHaarMeasure μ →
    ∀ (γ : G), IsRegularSemisimple D C γ →
      ∀ O : OrbitalMeasures D C μ γ 1,
        ∀ χ : Subgroup.center G →* ℂˣ, Continuous χ →
          ∀ f : TestFunction σ χ,
            (∀ θ ∈ normOneTemperedTraceFunctions.{u,v,w,0} D C χ μ, θ f = 0) →
              orbitalIntegral (normalized σ γ) O.quotient (fun g : G₁ => f.toFun g.val) = 0

/-- Separation by tempered traces realized on small Hilbert spaces implies the
fixed-measure tempered density statement in every Hilbert-space universe. -/
theorem fixedMeasureTemperedOrbitalDensity_of_separation
    (separation : HarrisNormOneTemperedOrbitalSeparation.{u,v,w} D C) :
    HarrisNormOneFixedMeasureTemperedOrbitalDensityStatement.{u,v,w,h} D C := by
  let : Module.Finite ℚ A := D.finite_rat
  obtain ⟨μ, hμ⟩ := exists_isHaarMeasure_normOne σ
  let : IsHaarMeasure μ := hμ
  refine ⟨μ, hμ, fun γ hγ => ?_⟩
  obtain ⟨O⟩ := nonempty_normalized_orbitalMeasures D C μ γ hγ.isSemisimple
  refine ⟨O.centralizer, O.quotient, O.haar, O.rightInvariant, O.compatible, ?_⟩
  intro χ hχ
  refine NormOneOrbitalInTemperedTraceClosure.of_separation D C χ γ hγ.isSemisimple O
    fun f hf => separation μ hμ γ hγ O χ hχ f fun θ hθ => ?_
  exact hf θ (normOneTemperedTraceFunctions_subset_ulift D C χ μ hθ)

end Langlands.Shimura.KottwitzReal
