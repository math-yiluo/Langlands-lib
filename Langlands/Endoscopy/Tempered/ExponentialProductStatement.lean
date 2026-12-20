import Langlands.Endoscopy.Tempered.BracketProductStatement
import Langlands.HarmonicAnalysis.UnitConjugation.ExponentialChart

/-! # Quadratic multiplication estimates for the local exponential -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Filter NormedSpace

universe f g y v

/-- Pull back a closed ultrametric ball, truncating negative radii at zero. -/
def chartBall {A : Type v} [NormedRing A] [IsUltrametricDist A]
    {Y : Type y} [AddCommGroup Y] (i : Y →+ A) (r : ℝ) : AddSubgroup Y where
  carrier := {x | ‖i x‖ ≤ max r 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change ‖i (x + y)‖ ≤ _
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  neg_mem' {x} hx := by
    change ‖i (-x)‖ ≤ _
    rwa [map_neg, norm_neg]

/-- Every local exponential chart compatible with a faithful realization
in an ultrametric Banach algebra has a quadratic product law on small balls.
The same constant works for all sufficiently small positive radii. -/
def ExponentialProductStatement : Prop :=
  ∀ (F : Type f) [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F]
    {A : Type v} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A] [IsUltrametricDist A]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Y : Type y} [AddCommGroup Y] [TopologicalSpace Y]
    (i : Y →+ A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G) (c : Y →+ Y →+ Y),
    Topology.IsEmbedding i → Function.Injective ρ → 0 ∈ e.source →
    (∀ x ∈ e.source, ρ (e x) = exp (i x)) →
    (∀ x y, i (c x y) = (2 : F)⁻¹ • (i x * i y - i y * i x)) →
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      QuadraticChart e (chartBall i r) (chartBall i (D * r ^ 2))
        (chartBall i (D ^ 2 * r ^ 3)) c

end Langlands.Endoscopy.Tempered
