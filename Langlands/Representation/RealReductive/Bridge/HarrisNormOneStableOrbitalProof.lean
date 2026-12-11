import Langlands.Representation.RealReductive.Bridge.HarrisNormOneStableOrbitalStatement
import Langlands.BaseChange.TwistedOrbitalEquiv
import Langlands.Shimura.PEL.HarrisKottwitzOrbitalIntegrability
import Langlands.Shimura.PEL.HarrisKottwitzStableInvariants
import Langlands.TraceFormula.CyclicInductionLocalMatching

/-! # Transport of stable orbital sums to the Harris norm-one realization -/

noncomputable section

open NumberField MeasureTheory
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura Langlands.Shimura.KottwitzReal
open scoped Langlands.RealReductive

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G₁" => ↥(normOne σ)
local notation "S" => harrisNormOneRealReductive D C

/-- Pushforward preserves the centralizer masses and transports every summand
with the scalar character factor of its common multiplier. -/
theorem harrisNormOneStableOrbital : HarrisNormOneStableOrbitalStatement.{u,v,w} D C := by
  let : Module.Finite ℚ A := D.finite_rat
  intro μ γ M
  let e := harrisNormOneSectionEquiv D C
  let δ (i : Fin M.size) := normalized σ (M.representatives i)
  let eH (i : Fin M.size) :=
    twistedCentralizerEquiv e (MonoidHom.id G₁) (MonoidHom.id (S).zeroGroup) (fun _ => rfl) (δ i)
  let eQ (i : Fin M.size) :=
    twistedOrbitQuotientEquiv e (MonoidHom.id G₁) (MonoidHom.id (S).zeroGroup) (fun _ => rfl) (δ i)
  let m (i : Fin M.size) : OrbitalMeasureData (R := S) (harrisNormOneMeasure D C μ) (e (δ i)) := by
    let O := M.orbital i
    letI : MeasurableSpace (sliceCentralizer D (M.representatives i)) := borel _
    letI : BorelSpace (sliceCentralizer D (M.representatives i)) := ⟨rfl⟩
    letI := O.haar
    letI := O.rightInvariant
    exact {
      centralizer := Measure.map (eH i) O.centralizer
      haar := (eH i).isHaarMeasure_map O.centralizer
      rightInvariant := isMulRightInvariant_map (eH i) O.centralizer
      quotient := Measure.map (eQ i) O.quotient
      compatible := isCompatible_map_equiv e _ _ (eH i) (fun _ => rfl) (eQ i) (fun _ => rfl)
        μ O.centralizer O.quotient O.compatible }
  refine ⟨m, ?_, ?_⟩
  · intro i
    let : MeasurableSpace (sliceCentralizer D (M.representatives i)) := borel _
    let : BorelSpace (sliceCentralizer D (M.representatives i)) := ⟨rfl⟩
    change (Measure.map (eH i) (M.orbital i).centralizer) Set.univ = _
    have heH : Measurable (eH i) := (eH i).continuous.measurable
    rw [Measure.map_apply heH MeasurableSet.univ, Set.preimage_univ]
  intro χ f f₀ hf
  let f₁ : (S).zeroGroup → ℂ := fun x => f₀ x
  have hcomp : f₁ ∘ e = fun g : G₁ => f.toFun g := funext hf
  unfold stableOrbitalIntegral
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hscale : scale σ (M.representatives i) = scale σ γ := by
    apply Units.ext
    change Real.sqrt |(multiplier σ (M.representatives i) : ℝ)| =
      Real.sqrt |(multiplier σ γ : ℝ)|
    rw [← multiplier_eq_of_isStablyConjugate D (M.inStableClass i)]
  have horb : orbitalIntegralOn (m i) f₁ =
      orbitalIntegral (δ i) (M.orbital i).quotient (f₁ ∘ e) :=
    (integrable_and_twistedOrbitalIntegral_map_equiv e (MonoidHom.id G₁)
      (MonoidHom.id (S).zeroGroup) (fun _ => rfl) (δ i) (M.orbital i).quotient f₁).2
  rw [orbitalTest_eq_scale_smul, hscale, horb, hcomp]
  change _ * orbitalIntegral (δ i) (M.orbital i).quotient
      (fun x : G₁ => (χ (scalarCentral σ (scale σ γ)) : ℂ) * f.toFun x) = _
  rw [orbitalIntegral_const_mul, mul_left_comm]

end Langlands.RealReductive.Bridge
