import Langlands.Stabilization.Geometric.ParabolicDistribution
import Langlands.Stabilization.Geometric.UnipotentOrbitalSlice

/-! # Normalized induction on a single ambient orbit -/

noncomputable section
open MeasureTheory Topology Langlands.HaarModulus
open scoped NNReal ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

attribute [local instance] ParabolicFactors.compactM ParabolicFactors.compactU

/-- The normalized constant term, with the compact integration inside
the radical integration as in the Levi integral on the height domain. -/
def ParabolicFactors.normalizedAverage {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] (T : ParabolicFactors G) (f : G → ℂ)
    (m : T.M) : ℂ :=
  let δ := restrictCharacter T.U T.M T.decomp.levi_le_normalizer
  ((NNReal.sqrt (δ m : ℝ≥0) : ℝ) : ℂ) *
    ∫ u : T.U, ∫ k : T.K, f (k.val⁻¹ * (m.val * u.val) * k.val) ∂T.dk ∂T.du

/-- If almost every point of one radical translate belongs to a single
ambient orbit, the induced measure is a positive multiple of its
orbital measure. The normalized evaluation picks up the square root
of the radical modulus at the representative. -/
def ParabolicSingleOrbitStatement : Prop :=
  ConjugacyMeasureStatement.{u} → ParabolicConjugacyMeasureStatement.{u} →
  ∀ {G L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]
    [LocallyCompactSpace L] [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L]
    (T : ParabolicFactors G) (e : L →* T.M), IsClosedEmbedding e →
    (∀ g : T.M, ∃ l : L, ∀ t, g⁻¹ * e t * g = e (l⁻¹ * t * l)) →
    ∀ (x : L) (y : G) (m : OrbitalLift.QuotientMeasure x) (n : OrbitalLift.QuotientMeasure y),
    IsFiniteMeasureOnCompacts m.image →
    (∀ᵐ u : T.U ∂T.du, IsConj y ((e x).val * u.val)) →
    let ρ := parabolicMeasure (m.onLevi e) T.du T.dk
    let δ := restrictCharacter T.U T.M T.decomp.levi_le_normalizer
    IsFiniteMeasureOnCompacts ρ ∧ ConjugacyInvariant ρ ∧
    ∃ c : ℝ≥0, c ≠ 0 ∧ ρ = (c : ℝ≥0∞) • n.image ∧
      ∀ f : G → ℂ, n.Converges f →
        Integrable f ρ ∧ m.Converges (T.normalizedAverage f ∘ e) ∧
        m.eval (T.normalizedAverage f ∘ e) =
          ((NNReal.sqrt (δ (e x) : ℝ≥0) : ℝ) : ℂ) * ((c : ℝ) : ℂ) * n.eval f

end Langlands.Stabilization.Geometric
