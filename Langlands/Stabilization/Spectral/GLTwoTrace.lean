import Langlands.Stabilization.Spectral.GLTwoSeparation
import Langlands.Stabilization.Spectral.CanonicalSeparation

/-! # The rational GL₂ exchange trace from the compact torus quotient -/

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
/-- The exchange trace has an unconditional inversion formula. Separation of the
full coefficient also uses the ambient canonical discrete trace estimate. -/
def GLTwoTraceFormula (b : GLTwoBorels) (h : ProperInputs.{0})
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] (B : Datum b.D.hG A) (S : Slice B) (c : ℂ) : Prop :=
  ∃ (R : ProperFamily b.D B Unit) (i : R.Pair) (fin : ∀ l, Fintype (RegularClass (R.levi l))),
    letI := fin
    (R.levi i.1).MF = parabolicLeviRationalImage ℚ b.X.p b.X.l ∧
    (∀ j : R.Pair, j = i) ∧
    (∃ hw : w ∈ twistedNormalizer Γ (R.levi i.1).MF B.θ, i.2.val = ⟦⟨w, hw⟩⟧) ∧
    (R.levi i.1).coefficient i.2.val = 1 / 4 ∧
    (∀ l, IsTorus (R.M l) ∧ CompactSpace (CanonicalQuotient ℚ (R.M l)) ∧
      CanonicalDiscreteTraceClass (R.P l).r.isCompatible.levi.isConnectedReductive ∧
      Nonempty (CountedDiscreteSpectrum b.D.hsmooth (R.source h l).ρ)) ∧
    (∀ f g, B.splitTest f (g, 0) = c * f g) ∧
    (CanonicalDiscreteTraceClass b.D.hG → R.Separates.{0,0,z} h) ∧
    ∀ (L : AdelicLevels ℚ G₂) (V : Finset (Langlands.Global.FinitePlace ℚ))
      (labels : Set (Label ℚ G₂ b.D.hsmooth)) (_ : DistinctLabels labels V) (s : labels)
      (f : CompactTest ℚ G₂),
      let P := R.terms h s.val L.L V
      let Z := fun (j : labels) p => (piDisc j.val L.L V B P f.integrable p).proper i
      R.Realizes h P.transferOp ∧
      R.Standard (fun a => (P.intertwiningOp a : (R.Q a).Space →L[ℂ] (R.P a.1).Space)) ∧
      TraceNormEstimate Z ∧ AbsoluteTraces (fun j p => operatorTrace (Z j p)) ∧
      ∃ hk : Integrable (fun g => c * f.val g) S.measure,
        let X := R.fibreOp h S s.val L.L V hk i
        IsTraceClass X ∧ (∫ p, operatorTrace (Z s p)) = operatorTrace X ∧
        ∀ T J, R.Realizes h T → R.Standard J →
          let t := fun p => R.mwSum h s.val L.L V f.integrable p T J
          Integrable t ∧ (∫ p, t p) = (1 / 4 : ℂ) * operatorTrace X

/-- The ordinary and pinned formulas use the same measured Borels. -/
def GLTwoTraceStatement : Prop :=
  ∃ (b : GLTwoBorels) (h : ProperInputs.{0}),
    GLTwoTraceFormula.{z} b h (Pinned.datum ℚ 2 (by decide)) (Pinned.slice ℚ 2 (by decide)) (2 : ℂ)⁻¹ ∧
    ∀ e : RealCharacterDual ℚ G₂ ≃L[ℝ] ℝ,
      GLTwoTraceFormula.{z} b h (ordinaryDatum b.D.hG e) (ordinaryDatum.normOneSlice b.D.hG e) 1

end Langlands.Stabilization.Spectral
