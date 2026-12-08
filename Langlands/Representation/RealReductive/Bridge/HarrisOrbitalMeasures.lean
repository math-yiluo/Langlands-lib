import Langlands.BaseChange.TwistedOrbitalEquiv
import Langlands.Representation.RealReductive.Bridge.SimilitudeSlices

/-!
# Harris orbital measures on the zero group

The equivalence of the norm-one group and `⁰G` carries the centralizer of the normalized
Harris point to its centralizer in `⁰G`. The ambient, centralizer and quotient measures
are pushed forward together. The resulting ordinary orbital integral evaluates the
same conjugacy orbit with the same measure.
-/

noncomputable section

open scoped Langlands.RealReductive
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura Langlands.Shimura.KottwitzReal MeasureTheory

namespace Langlands.RealReductive.Bridge

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

set_option quotPrecheck false

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ
local notation "G₀" => (harrisSimilitude D C).zeroGroup
local notation "e" => normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)

/-- Push forward the centralizer and quotient measures for a normalized Harris point. -/
def harrisOrbitalMeasureData {μ : Measure G₁} {γ : G} {c : ℝ}
    (O : OrbitalMeasures D C μ γ c) :
    OrbitalMeasureData (R := harrisSimilitude D C) (Measure.map e μ) (e (normalized σ γ)) := by
  let eH := twistedCentralizerEquiv e (MonoidHom.id G₁) (MonoidHom.id G₀) (fun _ => rfl)
    (normalized σ γ)
  let eQ := twistedOrbitQuotientEquiv e (MonoidHom.id G₁) (MonoidHom.id G₀) (fun _ => rfl)
    (normalized σ γ)
  letI : MeasurableSpace (sliceCentralizer D γ) := borel _
  letI : BorelSpace (sliceCentralizer D γ) := ⟨rfl⟩
  letI := O.haar
  letI := O.rightInvariant
  exact {
    centralizer := Measure.map eH O.centralizer
    haar := eH.isHaarMeasure_map O.centralizer
    rightInvariant := isMulRightInvariant_map eH O.centralizer
    quotient := Measure.map eQ O.quotient
    compatible := isCompatible_map_equiv e _ _ eH (fun _ => rfl) eQ (fun _ => rfl)
      μ O.centralizer O.quotient O.compatible }

/-- The orbital integral on `⁰G` agrees with the normalized Harris orbital integral. -/
theorem orbitalIntegralOn_harrisOrbitalMeasureData {μ : Measure G₁} {γ : G} {c : ℝ}
    (O : OrbitalMeasures D C μ γ c) (f : G → ℂ) :
    orbitalIntegralOn (harrisOrbitalMeasureData D C O) (fun g => f g) =
      orbitalIntegral (normalized σ γ) O.quotient (fun g : G₁ => f g) :=
  (integrable_and_twistedOrbitalIntegral_map_equiv e (MonoidHom.id G₁)
    (MonoidHom.id G₀) (fun _ => rfl) (normalized σ γ) O.quotient (fun g : G₀ => f g)).2

end Langlands.RealReductive.Bridge
