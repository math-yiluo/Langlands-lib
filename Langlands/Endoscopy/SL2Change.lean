import Langlands.Endoscopy.SL2Model
import Langlands.Endoscopy.TateStrip

/-! # Inversion on the open chart of SL₂ -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalFactor.PadicAbelian
open Langlands.Endoscopy.TateRecovery

namespace Langlands.Endoscopy.SL2

universe u

/-- The change of variables `a = -1/x` in the unnormalized intertwiner.
Both integrals converge absolutely throughout the positive half-plane. -/
def ChangeOfVariablesStatement {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (T : F.TopologicalData) : Prop :=
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  letI := borel F.Carrier
  letI : BorelSpace F.Carrier := ⟨rfl⟩
  ∀ (χ : Quasicharacter F.Carrier) (μ : AdditiveHaarMeasure F.Carrier) (s : ℂ),
    (∀ a : F.Carrierˣ, ‖(χ a : ℂ)‖ = 1) → 0 < s.re →
    ∀ (φ : SchwartzBruhat F.Carrier) (b : F.Carrier),
      Integrable (fun x => test χ s φ (chart x * chart b)) μ.measure ∧
      Integrable (zetaIntegrand T (translate φ b) χ s) μ.measure ∧
      intertwine μ (test χ s φ) (chart b) =
        (χ (-1) : ℂ) * zeta T μ.measure (translate φ b) χ s

end Langlands.Endoscopy.SL2
