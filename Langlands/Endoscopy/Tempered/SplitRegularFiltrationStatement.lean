import Langlands.Endoscopy.Tempered.GermFiltrationStatement
import Langlands.Endoscopy.Tempered.SplitFiltrationStatement

/-! # Whittaker tests on every split regular nilpotent orbit -/

noncomputable section
namespace Langlands.Endoscopy.SplitBC
open MeasureTheory HarmonicAnalysis Tempered NormedSpace
open scoped _root_.Matrix

/-- Every regular nilpotent in split types B and C carries the polar filtration
of a Whittaker datum obtained by a rational similitude from the pinned one. -/
def SplitRegularFiltrationStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (b : Family) (n : ℕ) (ψ : UnitaryAdditiveCharacter F),
    let G := points b n F
    let Y := lieSpace b n F
    letI := adjointAction b n F
    ∀ [IsModuleTopology F Y] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
      [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Y] [BorelSpace Y]
      (e : OpenPartialHomeomorph Y G) (d : Y → Module.End F Y),
      0 ∈ e.source → e 0 = 1 → (∀ z ∈ e.source, (e z).val.val = exp z.val) →
      (∀ z w, (d z w).val = z.val * w.val - w.val * z.val) →
      ∃ x : Y, (∃ g : G, g ∈ torus b n F ∧
          x.val = g.val.val * (∑ i : Fin n, negativeSimple b F i) * (g.val⁻¹).val) ∧
        ∀ y : Y, (∀ k : ℕ, y.val ^ k = 0 ↔ size b n ≤ k) →
        ∃ (P : (Mat b n F)ˣ) (a : Fˣ) (φ : G ≃ₜ* G),
          P.valᵀ * gram b n F * P.val = (a : F) • gram b n F ∧
          P.val * y.val * (P⁻¹).val = x.val ∧ (∀ g, (φ g).val = P * g.val * P⁻¹) ∧
          IsNilpotent y.val ∧ Module.finrank F (LinearMap.range (d y)) = 2 * n ^ 2 ∧
          ∀ (μ : Measure G) [μ.IsHaarMeasure] (dY : AdditiveHaarMeasure Y),
            PolarFiltration.{0,0} μ ((unipotent b n F).comap φ.toMonoidHom)
              ((whittaker b n ψ.complex).comp (φ.toMonoidHom.subgroupComap (unipotent b n F)))
              ψ (lieTrace b n F) dY e y (d y)

end Langlands.Endoscopy.SplitBC
