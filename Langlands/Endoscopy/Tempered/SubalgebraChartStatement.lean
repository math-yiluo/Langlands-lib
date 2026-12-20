import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.MetricSpace.Ultra.Basic

/-! # Restricting an exponential chart by a subalgebra condition -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Filter NormedSpace

universe f g y v

/-- A subgroup cut out locally by membership in a closed subalgebra inherits
an exponential chart on the corresponding linear subspace. -/
def SubalgebraChartStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F]
    {A : Type v} [NormedRing A] [NormedAlgebra F A] [IsUltrametricDist A] [CompleteSpace A]
    {G : Type g} [Group G] [TopologicalSpace G]
    {Y : Type y} [AddCommGroup Y] [Module F Y] [TopologicalSpace Y]
    (i : Y →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G),
    0 ∈ e.source → e 0 = 1 → (∀ x ∈ e.source, ρ (e x) = exp (i x)) →
    ∀ (S : Subalgebra F A) (P : Subgroup G) (W : Submodule F Y), IsClosed (S : Set A) →
    (∀ᶠ g in 𝓝 (1 : G), g ∈ P ↔ ρ g ∈ S) → (∀ x, x ∈ W ↔ i x ∈ S) →
      ∃ f : OpenPartialHomeomorph W P, 0 ∈ f.source ∧ f 0 = 1 ∧
        ∀ x ∈ f.source, (x : Y) ∈ e.source ∧ (f x : G) = e x

end Langlands.Endoscopy.Tempered
