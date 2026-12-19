import Langlands.Endoscopy.SU21.Whittaker
import Langlands.Endoscopy.SU21.GammaInduction
import Langlands.Endoscopy.GenericIntertwining.LocalCoefficient

/-! # The nonsplit rank-one coefficient in the strip of calculation -/

noncomputable section

open Langlands.HarmonicAnalysis

namespace Langlands.Endoscopy.SU21

universe u v

/-- The two-factor expression with `ξ = χ|Fˣ` and `κ = χ μ̃⁻¹` in the application. -/
def coefficientFactor {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : PadicField.{v} p}
    (TF : F.TopologicalData) (TE : E.TopologicalData)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    (ψ : @UnitaryAdditiveCharacter F.Carrier _ TF.topology)
    (dx : @AdditiveHaarMeasure F.Carrier _ TF.topology (@borel F.Carrier TF.topology))
    (dz : @AdditiveHaarMeasure E.Carrier _ TE.topology (@borel E.Carrier TE.topology))
    (η ξ : @Quasicharacter F.Carrier _ TF.topology)
    (κ : @Quasicharacter E.Carrier _ TE.topology) (s : ℂ) : ℂ :=
  letI := TF.topology
  (quadraticLambda TF η ψ dx)⁻¹ * TateRecovery.tateGamma TE κ (TF.traceCharacter TE ψ) dz s *
    TateRecovery.tateGamma TF (ξ * η) ψ dx (2 * s)

/-- In the open strip, the equation on the whole induced space characterizes
one nonzero scalar at each parameter. -/
def CoefficientStripStatement {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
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
    ∀ (χ : Quasicharacter E.Carrier) (μ : ContinuousMonoidHom (normOne F.Carrier E.Carrier) ℂˣ)
      (η : Quasicharacter F.Carrier),
      (∀ a, ‖(χ a : ℂ)‖ = 1) → (∀ a, ‖(μ a : ℂ)‖ = 1) → IsNormSign E.Carrier η →
      let ψE := TF.traceCharacter TE ψ
      let C := coefficientFactor TF TE ψ dx dz η (restrictChar F.Carrier χ) (inducingChar χ μ)
      ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → C s ≠ 0 ∧
        ∀ u : E.Carrier, ψE.complex u ≠ 1 → ∀ c : ℂ,
          (∀ f ∈ induced s χ μ, GenericIntertwining.LocalCoefficientAt c (whittaker ψE dz dy f)
            (regularWhittaker ψE dz dy u (intertwine dz dy f))) ↔ c = C s

end Langlands.Endoscopy.SU21
