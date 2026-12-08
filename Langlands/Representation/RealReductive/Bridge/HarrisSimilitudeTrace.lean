import Langlands.Representation.RealReductive.Bridge.SimilitudeSlices
import Langlands.Representation.RealReductive.Bridge.SimilitudeTestFunctions
import Langlands.Shimura.PEL.HarrisNormOneCentralCharacter
import Langlands.Shimura.PEL.HarrisTemperedOrbitalHaarScaling

/-!
# Tempered traces on the Harris norm-one slice

A trace function on the zero group of the Harris similitude realization pulls
back to a Harris tempered trace function for the same Hilbert representation.
-/

open MeasureTheory
open Langlands.Shimura Langlands.Shimura.KottwitzReal
open scoped Langlands.RealReductive

set_option autoImplicit false

namespace Langlands.RealReductive.Bridge

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "R" => harrisSimilitude D C

/-- Pull back a function of generic tests along the Harris test comparison. -/
def harrisSimilitudeTracePullback {χ : Subgroup.center G →* ℂˣ} :
    letI : Module.Finite ℚ A := D.finite_rat
    (TestFunction R (χ.comp (Subgroup.inclusion
      (harrisSimilitude_splitComponent_le_center D C))) → ℂ) →
      KottwitzReal.TestFunction σ χ → ℂ :=
  fun T f => T (harrisSimilitudeTestFunction D C f)

/-- Trace values for a tempered Harris representation on the zero group yield
an element of the Harris trace family with the prescribed split character. -/
theorem mem_normOneTemperedTraceFunctions_of_hasTraceOn
    (P : RealRepresentation.{u,v,w,h} D C) (μ : Measure (normOne σ))
    (hP : P.IsTempered μ) {χ : Subgroup.center G →* ℂˣ}
    (hχ : ∀ (r : positiveRealScalars) (x : P.Space),
      P.action (scalarPoint σ r.val) x = ((χ⁻¹) (scalarCentral σ r.val) : ℂ) • x) :
    letI : Module.Finite ℚ A := D.finite_rat
    ∀ T : TestFunction R (χ.comp (Subgroup.inclusion
        (harrisSimilitude_splitComponent_le_center D C))) → ℂ,
      (∀ f : TestFunction R (χ.comp (Subgroup.inclusion
          (harrisSimilitude_splitComponent_le_center D C))),
        HasTraceOn P.action (R).zeroGroup
          (Measure.map (normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)) μ) f (T f)) →
      harrisSimilitudeTracePullback D C T ∈
        normOneTemperedTraceFunctions.{u,v,w,h} D C χ μ := by
  let : Module.Finite ℚ A := D.finite_rat
  intro T hT
  let ι : positiveRealScalars →* Subgroup.center G :=
    ((scalarPoint σ).codRestrict _ (fun r => (scalarCentral σ r).2)).comp positiveRealScalars.subtype
  let ψ := (χ⁻¹).comp ι
  have hψ (r : positiveRealScalars) (x : P.Space) :
      P.action (scalarPoint σ r.val) x = (ψ r : ℂ) • x := hχ r x
  let ξ := centralCharacterOfUnitaryOnNormOne σ P.action P.irreducible hP.1 hψ
  have hξ := centralCharacterOfUnitaryOnNormOne_spec σ P.action P.irreducible hP.1 hψ
  refine ⟨P, ξ, hP, hξ.1, hξ.2, fun f => ?_⟩
  exact (hasTraceOn_map_normOneZeroGroupEquiv_iff σ (D.realPositiveKottwitzHom C)
    P.action μ f.toFun (T (harrisSimilitudeTestFunction D C f))).mp
      (hT (harrisSimilitudeTestFunction D C f))

end Langlands.RealReductive.Bridge
