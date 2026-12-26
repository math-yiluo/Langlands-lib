import Langlands.Stabilization.Spectral.GLTwoSeparation
import Langlands.Stabilization.Spectral.CanonicalSeparation

/-! # The fixed-label discrete coefficient of rational GL₂ -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Spectral

universe z

local notation "G₂" => GLTwo.G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup ℚ G₂
local notation "w" => GLTwoTransfer.exchange

set_option maxHeartbeats 3000000 in
/-- Separation with the explicit exchange remainder for the indicated slice. -/
def GLTwoFixedFormula (b : GLTwoBorels) (h : ProperInputs.{0})
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] (B : Datum b.D.hG A) (S : Slice B) (c : ℂ) : Prop :=
  ∃ (R : ProperFamily b.D B Unit) (i : R.Pair) (fin : ∀ l, Fintype (RegularClass (R.levi l))),
    letI := fin
    (R.levi i.1).MF = parabolicLeviRationalImage ℚ b.X.p b.X.l ∧
    (∀ j : R.Pair, j = i) ∧
    (∃ hw : w ∈ twistedNormalizer Γ (R.levi i.1).MF B.θ, i.2.val = ⟦⟨w, hw⟩⟧) ∧
    (R.levi i.1).coefficient i.2.val = 1 / 4 ∧
    (∀ f g, B.splitTest f (g, 0) = c * f g) ∧
    ∀ (L : AdelicLevels ℚ G₂) (V : Finset (Langlands.Global.FinitePlace ℚ))
      (s : Label ℚ G₂ b.D.hsmooth) {J : Type z} (f : J → AdelicGroupPoints ℚ G₂ → ℂ)
      (_ : ∀ t, IsRestrictedTensor b.D.hsmooth L.L V (f t)),
      let P := R.terms h s L.L V
      let k := fun t g => c * f t g
      R.Realizes h P.transferOp ∧
      R.Standard (fun a => (P.intertwiningOp a : (R.Q a).Space →L[ℂ] (R.P a.1).Space)) ∧
      ∃ (hf : ∀ t, Integrable (f t) Measure.haar) (hk : ∀ t, Integrable (k t) S.measure),
        let X := fun t => R.fibreOp h S s L.L V (hk t) i
        let rem := fun t => (1 / 4 : ℂ) * operatorTrace (X t)
        (∀ t, IntegrableTraces s L.L V B P (hf t)) ∧
        (∀ t, IsTraceClass (X t)) ∧
        (∀ t T W, R.Realizes h T → R.Standard W →
          let g := fun p => R.mwSum h s L.L V (hf t) p T W
          Integrable g ∧ (∫ p, g p) = rem t) ∧
        DiscreteTermSeparation (fun t => coefficient s L.L V B P (hf t) 0) rem
          (fun t => integratedOperator S.measure (norm_canonicalL2RightAction b.D.hG)
            (fun x => (continuous_canonicalL2RightAction_orbit b.D.hG x).aestronglyMeasurable)
            (k t) (hk t))
          B.U (levelSelectedParts b.D.hG b.D.hsmooth s.ν L.L V s.c)

/-- The ordinary and pinned coefficients at each label, with common measured Borels. -/
def GLTwoFixedStatement : Prop :=
  ∃ (b : GLTwoBorels) (h : ProperInputs.{0}),
    Nonempty (RealCharacterDual ℚ G₂ ≃L[ℝ] ℝ) ∧
    GLTwoFixedFormula.{z} b h (Pinned.datum ℚ 2 (by decide)) (Pinned.slice ℚ 2 (by decide)) (2 : ℂ)⁻¹ ∧
    ∀ e : RealCharacterDual ℚ G₂ ≃L[ℝ] ℝ,
      GLTwoFixedFormula.{z} b h (ordinaryDatum b.D.hG e) (ordinaryDatum.normOneSlice b.D.hG e) 1

end Langlands.Stabilization.Spectral
