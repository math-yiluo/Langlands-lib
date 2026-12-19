import Langlands.Endoscopy.SU21.Coefficient
import Langlands.Group.GL.UnramifiedCharacter

/-! # The unramified quadratic coefficient for trivial inducing characters -/

noncomputable section

open Langlands.HarmonicAnalysis Langlands.LocalFactor.PadicAbelian

namespace Langlands.Endoscopy.SU21

universe u v

/-- The Euler expression for the unramified quadratic calculation, with all
powers written using the base residue cardinality. -/
def unramifiedFactor {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    (TF : F.TopologicalData) (s : ℂ) : ℂ :=
  (1 - spectralVariable TF (2 * s)) / (1 - spectralVariable TF (2 - 2 * s)) *
  ((1 + spectralVariable TF (2 * s)) / (1 + spectralVariable TF (1 - 2 * s)))

/-- The conductor-zero specialization and a normalized tensor check at `s = 1/4`. -/
def UnramifiedStatement {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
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
    TF.ramificationIndex = TE.ramificationIndex → TF.additiveConductor ψ = 0 →
    let ψE := TF.traceCharacter TE ψ
    let η := TF.unramifiedCharacterContinuous (-1)
    let μ : ContinuousMonoidHom (normOne F.Carrier E.Carrier) ℂˣ := 1
    let x := spectralVariable TF (1 / 2)
    TE.residueCardinality = TF.residueCardinality ^ 2 ∧ TE.additiveConductor ψE = 0 ∧
    IsNormSign E.Carrier η ∧ quadraticLambda TF η ψ dx = 1 ∧
    IsLocalCoefficient ψE dz dy 1 μ (unramifiedFactor TF) ∧
    (∀ s : ℂ, 0 < s.re → s.re < 1 / 2 →
      coefficientFactor TF TE ψ dx dz η 1 1 s = unramifiedFactor TF s) ∧
    unramifiedFactor TF (1 / 4) = (1 + x + x ^ 2)⁻¹ ∧
    ∃ (φ : SchwartzBruhat E.Carrier) (h : SchwartzBruhat (TraceZero F.Carrier E.Carrier))
      (f : group F.Carrier E.Carrier → ℂ),
      TateRecovery.SupportedAway (fourierTransform ψE dz φ) ∧
      IsTestSection (1 / 4) 1 μ φ h f ∧ whittaker ψE dz dy f = 1 ∧
      WhittakerIntegrable ψE dz dy (intertwine dz dy f) ∧
      whittaker ψE dz dy (intertwine dz dy f) = 1 + x + x ^ 2

end Langlands.Endoscopy.SU21
