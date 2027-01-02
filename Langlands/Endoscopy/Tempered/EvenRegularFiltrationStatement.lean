import Langlands.Endoscopy.Tempered.GermFiltrationStatement
import Langlands.Endoscopy.Generic.EvenFiltration

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Generic MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Whittaker
open EvenOrthogonal EvenShift
open scoped _root_.Matrix

/-- Transport the pinned Whittaker tests to every regular even orthogonal nilpotent. -/
def EvenRegularFiltrationStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (m : ℕ) (d : Fˣ) (ψ : UnitaryAdditiveCharacter F) (c : Fˣ),
    let G := evenPoints m d
    let Y := lieSpace m d
    letI := evenLinearAdjoint m d
    ∀ [IsModuleTopology F Y] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
      [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Y] [BorelSpace Y]
      (e : OpenPartialHomeomorph Y G) (D : Y → Module.End F Y),
      0 ∈ e.source → e 0 = 1 → (∀ z ∈ e.source, (e z).val.val = NormedSpace.exp z.val) →
      (∀ z w, (D z w).val = z.val * w.val - w.val * z.val) →
      ∀ y : Y, IsNilpotent y.val → y.val ^ (2*m) ≠ 0 →
        ∃ (P : (Matrix (Index m) (Index m) F)ˣ) (r : Fˣ) (φ : G ≃ₜ* G),
          P.valᵀ * gram m d * P.val = (r : F) • gram m d ∧
          P.val * y.val * (P⁻¹).val = (2 : F)⁻¹ • shift m F ∧
          (∀ g, (φ g).val = P * g.val * P⁻¹) ∧
          Module.finrank F (LinearMap.range (D y)) = 2*m*(m+1) ∧
          ∀ (μ : Measure G) [μ.IsHaarMeasure] (dY : AdditiveHaarMeasure Y),
            PolarFiltration.{0,0} μ ((evenUnipotent m d).comap φ.toMonoidHom)
              ((evenWhittaker m d ψ c).comp (φ.toMonoidHom.subgroupComap (evenUnipotent m d)))
              ψ ((c : F) • lieTrace m d) dY e y (D y)

end Langlands.Endoscopy.Tempered
