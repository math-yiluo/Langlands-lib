import Langlands.Endoscopy.SU21.TraceIntegral
import Langlands.LocalFactor.Abelian.Padic

/-! # The two-field Fourier identity of AGIKMS, Lemma 2.7.2 -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalFactor.PadicAbelian

namespace Langlands.Endoscopy.SU21

universe u v

/-- Restrict a character to the units of the base field. -/
def restrictChar (F : Type u) {E : Type v} [Field F] [Field E] [Algebra F E]
    [TopologicalSpace F] [IsTopologicalRing F] [TopologicalSpace E] [IsTopologicalRing E]
    [IsModuleTopology F E]
    (χ : Quasicharacter E) : Quasicharacter F :=
  χ.comp ⟨Units.map (algebraMap F E).toMonoidHom,
    (IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F E)).units_map _⟩

/-- The identity before cancelling either Tate integral or using the functional equation. -/
def TraceFourierStatement {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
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
    ∀ (s : ℂ), 0 < s.re → s.re < 1 / 2 →
    ∀ (φ : SchwartzBruhat F.Carrier) (ϕ : SchwartzBruhat E.Carrier),
      let χ₀ := restrictChar F.Carrier χ
      let two : E.Carrierˣ := Units.mk0 2 two_ne_zero
      TateRecovery.absPower two (1 / 2) * zeta TF dx.measure φ χ₀ (2 * s) * lineIntegral dy χ s *
        zeta TE dz.measure (fourierTransform (TF.traceCharacter TE ψ) dz ϕ) χ⁻¹ (1 - s) =
      (χ two : ℂ) * TateRecovery.absPower two s * zeta TE dz.measure ϕ χ s *
        zeta TF dx.measure (fourierTransform ψ dx φ) χ₀⁻¹ (1 - 2 * s)

end Langlands.Endoscopy.SU21
