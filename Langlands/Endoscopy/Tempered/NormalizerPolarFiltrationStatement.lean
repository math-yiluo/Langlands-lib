import Langlands.Endoscopy.Tempered.GermFiltrationStatement
import Mathlib.Analysis.Normed.Algebra.Exponential

/-! # Whittaker tests under a normalizer of the group and its Lie space -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis NormedSpace

/-- Move the pinned filtration to any point related to the pinned point by
an ambient unit normalizing both spaces, for the pulled back character. -/
def NormalizerPolarFiltrationStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : Type} [Ring A] [Algebra F A]
    [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
    {G : Subgroup Aˣ} {Y : Submodule F A} [MulAction G Y]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    [FiniteDimensional F Y] [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : OpenPartialHomeomorph Y G) (ψ : UnitaryAdditiveCharacter F)
    (β : LinearMap.BilinForm F Y) (t : A →ₗ[F] F) (d : Y → Module.End F Y)
    (x y : Y) (P : Aˣ) (V : Subgroup G) (ξ : V →* ℂˣ),
    0 ∈ e.source → (∀ z ∈ e.source, (e z).val.val = exp z.val) →
    (∀ (g : G) (z : Y), (g • z).val = g.val.val * z.val * (g⁻¹).val.val) →
    (∀ z w, β z w = t (z.val * w.val)) → (∀ a b, t (a * b) = t (b * a)) →
    (∀ z w, (d z w).val = z.val * w.val - w.val * z.val) →
    (∀ u : Aˣ, P * u * P⁻¹ ∈ G ↔ u ∈ G) → (∀ a : A, P.val * a * (P⁻¹).val ∈ Y ↔ a ∈ Y) →
    P.val * y.val * (P⁻¹).val = x.val →
    (∀ (ν : Measure G) [ν.IsHaarMeasure] (dY : AdditiveHaarMeasure Y),
      PolarFiltration.{0,0} ν V ξ ψ β dY e x (d x)) →
    ∃ (b : G ≃ₜ* G) (L : Y ≃L[F] Y),
      (∀ g, (b g).val = P * g.val * P⁻¹) ∧
      (∀ z, (L z).val = P.val * z.val * (P⁻¹).val) ∧ L y = x ∧
      (∀ (g : G) z, L (g • z) = b g • L z) ∧ (∀ z w, β z w = β (L z) (L w)) ∧
      (∀ z, L (d y z) = d x (L z)) ∧
      Module.finrank F (LinearMap.range (d y)) = Module.finrank F (LinearMap.range (d x)) ∧
      (IsNilpotent x.val → IsNilpotent y.val) ∧
      ∀ (μ : Measure G) [μ.IsHaarMeasure] (dY : AdditiveHaarMeasure Y),
        PolarFiltration.{0,0} μ (V.comap b.toMonoidHom) (ξ.comp (b.toMonoidHom.subgroupComap V))
          ψ β dY e y (d y)

end Langlands.Endoscopy.Tempered
