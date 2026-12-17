import Langlands.Group.GL.LocalFieldTopology
import Langlands.Endoscopy.ArthurGamma
import Langlands.Endoscopy.TateRecoveryStatement
import Langlands.LocalFactor.Abelian.Gamma

/-! # The unitary strip for the rank-one Tate calculation -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalFactor.PadicAbelian

namespace Langlands.Endoscopy.TateRecovery

universe u

/-- The ordinary Tate gamma expression. Interpret it on the common regular
set, or as a representative of punctured meromorphic germs. -/
def tateGamma {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)
    (χ : @Quasicharacter F.Carrier _ T.topology)
    (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)
    (μ : @AdditiveHaarMeasure F.Carrier _ T.topology (@borel F.Carrier T.topology)) : ℂ → ℂ :=
  letI := T.topology
  letI := borel F.Carrier
  LocalFactor.ordinaryGamma (lFactor T χ) (lFactor T χ⁻¹) (epsilon T χ ψ μ.measure)

/-- AGIKMS §2.7, (FE) on the open unitary strip, including the domain and
nonvanishing needed for division by the ordinary gamma factor. -/
def TateStripStatement {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (T : F.TopologicalData) : Prop :=
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  letI := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  letI := borel F.Carrier
  letI : BorelSpace F.Carrier := ⟨rfl⟩
  ∀ (χ : Quasicharacter F.Carrier) (ψ : UnitaryAdditiveCharacter F.Carrier)
    (μ : AdditiveHaarMeasure F.Carrier) (s : ℂ),
    (∀ a : F.Carrierˣ, ‖(χ a : ℂ)‖ = 1) → IsSelfDual ψ μ → 0 < s.re → s.re < 1 →
    ∃ h : GammaRegularAt T χ s,
      tateGamma T χ ψ μ s = gammaValue T χ ψ μ ⟨s, h⟩ ∧ tateGamma T χ ψ μ s ≠ 0 ∧
      ∀ φ : SchwartzBruhat F.Carrier,
        Integrable (zetaIntegrand T φ χ s) μ.measure ∧
        Integrable (zetaIntegrand T (fourierTransform ψ μ φ) χ⁻¹ (1 - s)) μ.measure ∧
        zeta T μ.measure (fourierTransform ψ μ φ) χ⁻¹ (1 - s) =
          tateGamma T χ ψ μ s * zeta T μ.measure φ χ s

end Langlands.Endoscopy.TateRecovery
