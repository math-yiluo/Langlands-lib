import Langlands.Stabilization.Geometric.ConjugacyMeasure

/-! # Finite expansions of conjugation invariant measures -/

noncomputable section

open MeasureTheory Langlands.TraceFormula Langlands.QuotientIntegration
open scoped ENNReal NNReal

set_option autoImplicit false

universe u v w

namespace Langlands.Stabilization.Geometric

namespace OrbitalLift.QuotientMeasure

variable {G : Type u} [Group G] [TopologicalSpace G] {x : G} (m : QuotientMeasure x)

/-- The image of the quotient measure under the conjugation map. -/
def image [MeasurableSpace G] : Measure G :=
  letI := borel (LeftQuotient (twistedCentralizer (MonoidHom.id G) x))
  m.ν.map (twistedOrbitFunction (MonoidHom.id G) x id)

/-- Absolute convergence on the given orbit. -/
def Converges (f : G → ℂ) : Prop :=
  letI := borel (LeftQuotient (twistedCentralizer (MonoidHom.id G) x))
  Integrable (twistedOrbitFunction (MonoidHom.id G) x f) m.ν

/-- The ordinary orbital integral against the given quotient measure. -/
def eval (f : G → ℂ) : ℂ :=
  letI := borel (LeftQuotient (twistedCentralizer (MonoidHom.id G) x))
  orbitalIntegral x m.ν f

end OrbitalLift.QuotientMeasure

/-- Finite orbital expansion and detection of its nonzero terms by open sets
of parameters when almost all classes are locally constant in those parameters. -/
def OrbitalMeasureExpansionStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [SigmaFinite μ], ConjugacyInvariant μ →
    ∀ {B : Type v} [Fintype B] (x : B → G), (∀ i j, IsConj (x i) (x j) → i = j) →
    ∀ m : ∀ i, OrbitalLift.QuotientMeasure (x i),
    let expands := fun c : B → ℝ≥0 =>
      μ = ∑ i, (c i : ℝ≥0∞) • (m i).image ∧
      (∀ i, c i ≠ 0 ↔ μ {y | IsConj (x i) y} ≠ 0) ∧
      ∀ f : G → ℂ, (∀ i, (m i).Converges f) → Integrable f μ ∧
        (∫ y, f y ∂μ) = ∑ i, ((c i : ℝ) : ℂ) * (m i).eval f
    ((∀ᵐ y ∂μ, ∃ i, IsConj (x i) y) → ∃ c, expands c) ∧
    ∀ {U : Type w} [TopologicalSpace U] (a : U → G) {D : Set U}, Dense D →
      (∀ z ∈ D, ∃ i, IsConj (x i) (a z)) →
      (∀ᵐ y ∂μ, (interior {z | IsConj y (a z)}).Nonempty) →
      ∃ c, expands c ∧ ∀ i, c i ≠ 0 → (interior {z | IsConj (x i) (a z)}).Nonempty

end Langlands.Stabilization.Geometric
