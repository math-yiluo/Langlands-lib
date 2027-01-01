import Langlands.Endoscopy.CoTempered.ArthurEvenMeasure
import Langlands.Endoscopy.CoTempered.ArthurSelectedOrbits
import Langlands.Endoscopy.CoTempered.ArthurRefinementOrbits

/-! # The corrected inclusion in Weyl coordinates -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open MeasureTheory GenericIntertwining ClassicalTits.Even LocalFactor.PadicAbelian
open EvenOrthogonal.MatrixModel (points standardParabolic)
open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
open scoped Langlands.Endoscopy.ClassicalTits.Even.PadicFull
open scoped ENNReal
universe u

set_option maxHeartbeats 3800000 in
/-- Transfer the fixed Arthur measure through both Weyl transports. The
corrected inclusion conjugates by the inverse Levi correction. -/
def ArthurEvenLineStatement : Prop :=
  ∀ (hf : FullParabolicStatement.{u}) {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (m : ℕ) (d : F.Carrierˣ) {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier}
    (μF : SelfDualHaar (PadicField.canonicalTopologicalData F) ψ)
    (s : EvenOrthogonal.StandardFlag m d),
    let D := fullParabolic hf F s
    let E := standardParabolic F (stableFlag s)
    let j := Subgroup.inclusion (points_le_fullPoints F m d)
    ∀ (w : Lift D D), (w.rep ∈ special m d ∨ s.wing = none ∨ s.cuts.last = m) →
      ∃ (b : D.M) (v : Lift E E), j v.rep = b.val * w.rep ∧
        let J := (MulAut.conj b.val⁻¹).toMonoidHom.comp j
        Continuous J ∧ w.rep⁻¹ = b.val * J v.rep⁻¹ ∧
        ∃ (rad : ∀ n : E.N, J n ∈ D.N) (ι : v.domain ≃ₜ w.domain),
          (∀ n : E.N, ι (Quotient.mk _ n) = Quotient.mk _ (⟨J n,rad n⟩ : D.N)) ∧
          ∀ (C : ArthurSection D w.pullback) (B : ArthurSection E v.pullback),
          letI := C.measurable
          letI := B.measurable
          BorelSpace (WeylQuotient D.N w.pullback.N 1) →
          BorelSpace (WeylQuotient E.N v.pullback.N 1) →
          (∀ t, C.μ t = fullOrthogonalArthurMeasure F m d μF D.toLevi w.pullback t) →
          (∀ t, B.μ t = evenOrthogonalArthurMeasure F m d μF E.toLevi v.pullback t) →
          MeasurePreserving (w.transports_pullback.quotient.symm ∘ ι ∘
            v.transports_pullback.quotient) B.μ C.μ ∧
          (∀ c d : ℂ, C.MultiplierTest B c d → C.MatchesWeyl B ι c d) ∧
          ((∀ n : E.N, J n ∈ C.K ↔ n.val ∈ B.K) →
            ∀ m : ℝ≥0∞, B.Calibrated B.radicalLevel m → C.Calibrated C.radicalLevel m)

end Langlands.Endoscopy.CoTempered
