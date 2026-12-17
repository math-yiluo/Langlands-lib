import Langlands.Endoscopy.SU21.TraceFourier
import Langlands.Endoscopy.TateStrip

/-! # The skew-line integral as a quotient of two Tate gamma factors -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis
open scoped Topology

namespace Langlands.Endoscopy.SU21

universe u v

/-- Lemma 2.7.2 over the whole half-plane. The analytic germ specifies the
value even at common zeros of the two gamma factors. -/
def TraceIdentityStatement {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    (TF : F.TopologicalData) (TE : E.TopologicalData)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    [Algebra.IsQuadraticExtension F.Carrier E.Carrier] : Prop :=
  letI := TF.topology
  letI := TE.topology
  letI := TF.valuativeRel
  letI := TE.valuativeRel
  letI := TF.localField
  letI := TE.localField
  letI : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  letI : CharZero E.Carrier := Algebra.charZero_of_charZero (Padic p) E.Carrier
  letI : FiniteDimensional F.Carrier E.Carrier := Module.Finite.right (Padic p) F.Carrier E.Carrier
  letI := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  letI := LocalFieldTopology.totallyDisconnectedSpace E.Carrier
  letI := borel F.Carrier
  letI := borel E.Carrier
  letI : BorelSpace F.Carrier := ⟨rfl⟩
  letI : BorelSpace E.Carrier := ⟨rfl⟩
  ∀ [IsModuleTopology F.Carrier E.Carrier] (ψ : UnitaryAdditiveCharacter F.Carrier)
    (dx : AdditiveHaarMeasure F.Carrier) (dy : AdditiveHaarMeasure (TraceZero F.Carrier E.Carrier))
    (dz : AdditiveHaarMeasure E.Carrier),
    IsSelfDual ψ dx → LineSelfDual ψ dy → IsSelfDual (TF.traceCharacter TE ψ) dz →
    ∀ (χ : Quasicharacter E.Carrier), (∀ a, ‖(χ a : ℂ)‖ = 1) →
    let χ₀ := restrictChar F.Carrier χ
    let two : E.Carrierˣ := Units.mk0 2 two_ne_zero
    let γE := TateRecovery.tateGamma TE χ (TF.traceCharacter TE ψ) dz
    let γF := TateRecovery.tateGamma TF χ₀ ψ dx
    let R := fun s : ℂ => (χ two : ℂ) * TateRecovery.absPower two (s - 1 / 2) *
      (γF (2 * s) / γE s)
    ∀ s : ℂ, s.re < 1 / 2 →
      Integrable (lineIntegrand χ s) dy.measure ∧ AnalyticAt ℂ (lineIntegral dy χ) s ∧
      (γE s ≠ 0 → lineIntegral dy χ s = R s) ∧
      ∀ᶠ t in 𝓝[≠] s, γE t ≠ 0 ∧ lineIntegral dy χ t = R t

end Langlands.Endoscopy.SU21
