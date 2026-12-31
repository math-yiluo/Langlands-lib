import Langlands.Endoscopy.Tempered.StabilizerFrameStatement
import Langlands.Endoscopy.Tempered.OrbitFormLatticeStatement
import Langlands.Endoscopy.Generic.QuotientOrbits
import Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPairingTransport

/-! # Normalizing a matrix orbit by the alternating form and the centralizer frame -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.Matrix Generic MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation NormedSpace
open scoped NNReal Matrix.Norms.Elementwise

set_option maxHeartbeats 1600000 in
/-- On a matrix orbit with a convergent quotient integral, the frame mass
required by the regular slice calculation is attained by rescaling the
orbital measure by a positive constant. -/
def MatrixOrbitNormalizationStatement : Prop :=
  ∀ {F E ι B : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CompleteSpace F] [CharZero F] [NontriviallyNormedField E] [NormedAlgebra F E]
    [FiniteDimensional F E] [IsUltrametricDist E] [Fintype ι] [DecidableEq ι] [Fintype B]
    {H : Subgroup (Matrix ι ι E)ˣ} {Z : Submodule F (Matrix ι ι E)} [MulAction H Z]
    [MeasurableSpace H] [BorelSpace H] [MeasurableSpace Z] [BorelSpace Z]
    [MeasurableSpace (B → F)] [BorelSpace (B → F)]
    {μ : Measure H} (db : Measure (B → F)) [db.IsAddHaarMeasure]
    (e : OpenPartialHomeomorph Z H) (ψ : UnitaryAdditiveCharacter F)
    (β : LinearMap.BilinForm F Z) (t : E →ₗ[F] F) (x : Z) (d : Z →ₗ[F] Z)
    (C : (B → F) →L[F] Z) (D : Distribution Z),
    let dy := pairingSelfDualMeasure ψ β
    0 ∈ e.source → e 0 = 1 → (∀ z ∈ e.source, (e z).val.val = exp z.val) →
    (∀ g : H, (g • x).val = g.val.val * x.val * (g⁻¹).val.val) →
    (∀ y z, β y z = t (trace (y.val * z.val))) → (∀ y, (∀ z, β y z = 0) → y = 0) →
    (∀ z, (d z).val = x.val * z.val - z.val * x.val) →
    Function.Injective C → (∀ z : Z, Commute z.val x.val ↔ z ∈ C.range) →
    QuotientOrbital μ x D →
    ∃ (N : OrbitTerm μ Z) (a : ℝ≥0), N.x = x ∧ N.weight = 1 ∧ a ≠ 0 ∧
      N.integral = (a : ℂ) • D ∧ QuotientOrbital μ x N.integral ∧
      ∃ M : AddSubgroup Z, IsOpen (M : Set Z) ∧ IsCompact (M : Set Z) ∧
        (∀ y, (∀ z ∈ M, ψ.complex (β z (d y)) = 1) ↔
          y ∈ M ⊔ (LinearMap.ker d).toAddSubgroup) ∧
        let q := (dy.real (M : Set Z) : ℂ) / (db.real (C ⁻¹' (M : Set Z)) : ℂ)
        q ≠ 0 ∧ N.FrameMass e C db q

end Langlands.Endoscopy.Tempered
