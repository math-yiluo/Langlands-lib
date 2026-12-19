import Langlands.Endoscopy.SU21.Whittaker
import Langlands.Endoscopy.SU21.CentralAverage
import Langlands.Endoscopy.SU21.TraceIdentity

/-! # Evaluation after intertwining a tensor section on the open strip -/

noncomputable section

open Langlands.HarmonicAnalysis

namespace Langlands.Endoscopy.SU21

universe u v

/-- The ratio of three Tate gamma factors before quadratic induction. -/
def TestEvaluationStatement {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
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
    ∀ (χ : Quasicharacter E.Carrier) (μ : ContinuousMonoidHom (normOne F.Carrier E.Carrier) ℂˣ),
      (∀ a, ‖(χ a : ℂ)‖ = 1) → (∀ a, ‖(μ a : ℂ)‖ = 1) →
      ∀ (s : ℂ), 0 < s.re → s.re < 1 / 2 →
      let ψE := TF.traceCharacter TE ψ
      let γE := fun κ => TateRecovery.tateGamma TE κ ψE dz
      let γF := TateRecovery.tateGamma TF (restrictChar F.Carrier χ) ψ dx
      ∀ (φ : SchwartzBruhat E.Carrier) (h : SchwartzBruhat (TraceZero F.Carrier E.Carrier))
        (f : group F.Carrier E.Carrier → ℂ),
        TateRecovery.SupportedAway (fourierTransform ψE dz φ) → IsTestSection s χ μ φ h f →
        WhittakerIntegrable ψE dz dy (intertwine dz dy f) ∧
        whittaker ψE dz dy (intertwine dz dy f) =
          γF (2 * s) / (γE (inducingChar χ μ) s * γE (normLift F.Carrier χ) (2 * s)) *
            whittaker ψE dz dy f

end Langlands.Endoscopy.SU21
