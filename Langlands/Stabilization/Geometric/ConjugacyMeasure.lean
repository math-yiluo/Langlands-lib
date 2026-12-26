import Langlands.Stabilization.Geometric.OrbitalLift

/-! # Invariant measures on a single conjugacy class -/

noncomputable section

open MeasureTheory Langlands.TraceFormula
open scoped ENNReal NNReal

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

/-- Conjugation invariance on the group, using right conjugation. -/
def ConjugacyInvariant {G : Type u} [Group G] [MeasurableSpace G] (μ : Measure G) : Prop :=
  ∀ g : G, μ.map (fun y => g⁻¹ * y * g) = μ

/-- Proportionality for σ-finite measures carried by a conjugacy class and
comparison of a restriction with the orbital measure from the stabilizer quotient. -/
def ConjugacyMeasureStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (x : G) (μ : Measure G) [SigmaFinite μ], ConjugacyInvariant μ →
    ((∀ᵐ y ∂μ, IsConj x y) → ∀ (ν : Measure G) [SigmaFinite ν], ν ≠ 0 →
      ConjugacyInvariant ν → (∀ᵐ y ∂ν, IsConj x y) →
      ∃ c : ℝ≥0, μ = (c : ℝ≥0∞) • ν ∧ (c ≠ 0 ↔ μ ≠ 0)) ∧
    (MeasurableSet {y | IsConj x y} ∧ ∀ m : OrbitalLift.QuotientMeasure x,
      letI := borel (Langlands.QuotientIntegration.LeftQuotient (twistedCentralizer (MonoidHom.id G) x))
      let p := twistedOrbitFunction (MonoidHom.id G) x id
      MeasurableEmbedding p ∧ ∃ c : ℝ≥0,
        μ.restrict {y | IsConj x y} = (c : ℝ≥0∞) • m.ν.map p ∧
        (c ≠ 0 ↔ μ {y | IsConj x y} ≠ 0))

end Langlands.Stabilization.Geometric
