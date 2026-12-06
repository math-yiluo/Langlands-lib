import Langlands.Shimura.PEL.HarrisKottwitzCentralizerHaar
import Langlands.Shimura.PEL.HarrisKottwitzCentreNormalization
import Langlands.Shimura.PEL.HarrisKottwitzNormOneRepresentation
import Langlands.Shimura.PEL.HarrisKottwitzSplitCharacter
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The packet conditions in the positive-multiplier chart -/

noncomputable section

open NumberField Algebra MeasureTheory MeasureTheory.Measure Langlands.Archimedean
open scoped Classical InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem hasDerivAt_zero_of_mul (f : ℝ → ℂ) (hf : Continuous f)
    (h₁ : f 0 = 1) (hmul : ∀ t u, f (t + u) = f t * f u) :
    HasDerivAt f (deriv f 0) 0 := by
  let F (t : ℝ) : ℂ := ∫ x in 0..t, f x
  have hF (t : ℝ) : HasDerivAt F (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  obtain ⟨b, hb⟩ : ∃ b : ℝ, F b ≠ 0 := by
    by_contra! h
    have hzero : HasDerivAt F 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq (Filter.Eventually.of_forall h)
    exact one_ne_zero (h₁.symm.trans ((hF 0).unique hzero))
  have he (t : ℝ) : F (t + b) - F t = f t * F b := by
    change (∫ x in 0..t + b, f x) - (∫ x in 0..t, f x) = f t * ∫ x in 0..b, f x
    rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
    calc
      (∫ x in t..t + b, f x) = ∫ x in 0..b, f (x + t) := by
        rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm b t]
      _ = _ := by simp only [hmul, intervalIntegral.integral_mul_const, mul_comm (f t)]
  have hshift : HasDerivAt (fun t => F (t + b)) (f b) 0 := by
    have hstep : HasDerivAt (fun t : ℝ => t + b) 1 0 :=
      (hasDerivAt_id 0).add_const b
    simpa only [Function.comp_def, one_smul] using (hF b).scomp_of_eq 0 hstep (zero_add b).symm
  have h := ((hshift.sub (hF 0)).div_const (F b)).congr_of_eventuallyEq
    (f₁ := f) (Filter.Eventually.of_forall fun t => by
      change f t = (F (t + b) - F t) / F b
      rw [he, mul_div_cancel_right₀ _ hb])
  simpa only [h.deriv] using h

open AlgebraInvolution

variable {A : Type*} [Ring A] [Algebra ℚ A]
  (σ : AlgebraInvolution ℚ A)

/-- A continuous central character is differentiable on the positive scalar exponential. -/
theorem hasDerivAt_positiveScalarCharacter (χ : Subgroup.center (σ.Points ℝ) →* ℂˣ)
    (hχ : Continuous χ) :
    let f := fun t => (χ (scalarCentral σ (positiveRealScalarExp t).val) : ℂ)
    HasDerivAt f (deriv f 0) 0 := by
  let f (t : ℝ) : ℂ := χ (scalarCentral σ (positiveRealScalarExp t).val)
  change HasDerivAt f (deriv f 0) 0
  have hexp : Continuous (fun t : ℝ => (positiveRealScalarExp t).val) := by
    rw [Units.continuous_iff]
    exact ⟨Real.continuous_exp, Real.continuous_exp.inv₀ Real.exp_ne_zero⟩
  apply hasDerivAt_zero_of_mul f
  · have hs : Continuous (scalarCentral σ) := (continuous_scalarPoint σ).subtype_mk _
    exact Units.continuous_val.comp (hχ.comp (hs.comp hexp))
  · have hs : scalarCentral σ 1 = 1 := Subtype.ext ((scalarPoint σ).map_one)
    simp only [f, positiveRealScalarExp_zero, Subgroup.coe_one, hs, χ.map_one, Units.val_one]
  · intro t u
    have ht : (positiveRealScalarExp (t + u)).val =
        (positiveRealScalarExp t).val * (positiveRealScalarExp u).val :=
      Units.ext (Real.exp_add t u)
    have hs (r s : ℝˣ) : scalarCentral σ (r * s) = scalarCentral σ r * scalarCentral σ s :=
      Subtype.ext ((scalarPoint σ).map_mul r s)
    simp only [f, ht, hs, χ.map_mul, Units.val_mul]

section Packet

universe u v w a j h

variable {E : Type u} {F : Type v} {B : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring B] [Algebra E B] [Algebra F B] [IsScalarTower E F B]
  [Algebra ℚ B] [IsScalarTower ℚ E B]
  {n : ℕ} (D : CentralSimpleUnitaryData E F B n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W] [FiniteDimensional L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
  {J : Type j} (e : (E →+* ℝ) ≃ J) {V : Type h}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (hpos : ∀ g : normOne D.rationalInvolution, 0 < (multiplier D.rationalInvolution g.val : ℝ))
  (χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ)
  (π : HarrisUnitaryGroup n J (e C.distinguished) →* (V →L[ℂ] V))
  (δ : HarrisUnitaryLieAlgebra n J →ₗ⁅ℂ⁆ Module.End ℂ
    (FiniteVectors.subrepresentation ((linearRepresentation π).comp
      (harrisUnitaryCompact n J (e C.distinguished)).subtype)).toSubmodule)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ₀" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ₀ ℝ
local notation "G₁" => ↥(normOne σ₀)
local notation "U" => HarrisUnitaryGroup n J (e d)
local notation "Ku" => harrisUnitaryCompact n J (e d)
local notation "Vᵤ" =>
  (FiniteVectors.subrepresentation ((linearRepresentation π).comp (Ku).subtype)).toSubmodule
local notation "ρᵤ" => (FiniteVectors.subrepresentation ((linearRepresentation π).comp (Ku).subtype)).toRepresentation
local notation "φ" => D.complexLieChartEquiv C
local notation "inc" => normOneLieInclusion D C
local notation "η" => harrisReindexedNormOneChart D C e hpos
local notation "δ₁" => δ.comp (harrisUnitaryLiePlaceReindex e).toLieHom

set_option maxHeartbeats 1500000 in
/-- Construct a packet member from the Hilbert and character data in the unitary chart. -/
def harrisNormOnePacketRepresentation [MeasurableSpace U] [BorelSpace U]
    (hirr : IsIrreducibleCoefficient D ρ)
    (hχ : HasCentralCharacter σ₀ (D.coefficientRepresentation ρ) χ)
    (hπ : IsContinuousRepresentation π) (hirrπ : IsTopologicallyIrreducible π)
    (hadm : Langlands.Archimedean.IsAdmissible π Ku)
    (hGK : (harrisUnitaryStabilizerPair n J (e d)).IsGKModule ρᵤ δ)
    (hdiff : ∀ {γ : ℝ → U} {Y : HarrisUnitaryLieAlgebra n J}, IsHarrisUnitaryTangent γ Y →
      ∀ x : Vᵤ, HasDerivAt (fun t => π (γ t) (x : V)) (δ Y x : V) 0)
    (hunit : ∀ (g : U) (x y : V), ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hLp : ∀ (ν : Measure U) [IsHaarMeasure ν] [IsMulRightInvariant ν] [SFinite ν],
      ∀ x y : V, MemLp (fun g : U => ⟪x, π g y⟫_ℂ) 2 ν)
    (hcen : ∀ (z : Subgroup.center G) (hz : z.val ∈ normOne σ₀) (x : V),
      π (η (Subtype.mk z.val hz : G₁)) x = (χ⁻¹ z : ℂ) • x)
    (hinf : HasCommonInfinitesimalCharacter
      ((coefficientDualLie D ρ).comp (inc)) δ₁)
    (μ : Measure G₁) [IsHaarMeasure μ] :
    {P : RealRepresentation.{u,v,w,h} D C // IsPacketMember D C ρ μ χ P} := by
  let : Module.Finite ℚ B := D.finite_rat
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ₀
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ₀
  let : IsMulRightInvariant μ := isMulRightInvariant_normOne D C μ
  let hn : 0 < n := Nat.zero_lt_of_lt D.rank_gt_one
  have hcont : Continuous χ⁻¹ := (continuous_coefficientCharacter D ρ hirr χ hχ).inv
  have hderiv := hasDerivAt_positiveScalarCharacter σ₀ χ⁻¹ hcont
  let s := deriv (fun t => (χ⁻¹ (scalarCentral σ₀ (positiveRealScalarExp t).val) : ℂ)) 0
  let P := harrisNormOneRealRepresentation D C e hn hpos χ⁻¹ π s δ
    hcont hderiv hπ hirrπ hadm hGK hdiff
  have hcentre : HasCentralCharacter σ₀ P.linearAction χ⁻¹ :=
    (hasCentralCharacter_transportNormOneAction_iff σ₀ (η) χ⁻¹ π).mpr hcen
  refine ⟨P, ⟨fun g x y => inner_transportNormOneAction σ₀ (η) χ⁻¹ π hunit g x y, ?_⟩,
    hcentre, ?_⟩
  · intro x y
    exact memLp_transportNormOneAction_coeff σ₀ (η) χ⁻¹ π hLp μ (x : P.Space) (y : P.Space)
  · apply (hasDualInfinitesimalCharacter_iff_normOne_of_centralCharacter D C ρ χ P hirr hχ hcentre).2
    let ev := transportNormOneFiniteEquiv D C e hn hpos χ⁻¹ π
    let adj := ev.symm.conjAlgEquiv ℂ
    have he : UniversalEnvelopingAlgebra.lift ℂ (P.lie.comp (inc)) =
        adj.toAlgHom.comp (UniversalEnvelopingAlgebra.lift ℂ δ₁) := by
      apply UniversalEnvelopingAlgebra.hom_ext
      apply LieHom.ext
      intro X
      change UniversalEnvelopingAlgebra.lift ℂ (P.lie.comp (inc))
          (UniversalEnvelopingAlgebra.ι ℂ X) =
        adj (UniversalEnvelopingAlgebra.lift ℂ δ₁ (UniversalEnvelopingAlgebra.ι ℂ X))
      rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
      change adj (extendNormOneLieAction D C s δ₁ (inc X)) = adj (δ₁ X)
      apply congrArg adj
      have hfactor : (φ (inc X)).factor = 0 := by
        change ((φ) ((φ).symm (harrisUnitaryLieInclusion n I X))).factor = 0
        rw [LieEquiv.apply_symm_apply]
        rfl
      change δ₁ (normOneLieProjection D C (inc X)) + ((φ (inc X)).factor / 2 * s) • 1 = δ₁ X
      simp only [normOneLieProjection_inclusion, hfactor, zero_div, zero_mul, zero_smul, add_zero]
    intro z
    obtain ⟨c, hc, hc'⟩ := hinf z
    refine ⟨c, hc, ?_⟩
    rw [he]
    change adj (UniversalEnvelopingAlgebra.lift ℂ δ₁ z) = c • 1
    rw [hc']
    exact (adj.toLinearEquiv.map_smul c 1).trans (congrArg (c • ·) adj.map_one)

end Packet

end Langlands.Shimura.KottwitzReal
