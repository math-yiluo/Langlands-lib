import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.MetricSpace.Ultra.Basic

/-! # Exponential charts on isometry groups -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered

/-- In a complete algebra with a continuous linear anti-homomorphism, the
exponential identifies skew elements with isometries locally. -/
def IsometryExponentialStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F]
    {A : Type} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A]
    (Q : Aˣ) (σ : A →L[F] A) (L : Submodule F A) (G : Subgroup Aˣ),
    σ 1 = 1 → (∀ x y, σ (x * y) = σ y * σ x) →
    (∀ z, z ∈ L ↔ σ z * Q.val + Q.val * z = 0) →
    (∀ᶠ g in 𝓝 (1 : Aˣ), g ∈ G ↔ σ g.val * Q.val * g.val = Q.val) →
    ∃ e : OpenPartialHomeomorph L G, 0 ∈ e.source ∧ e 0 = 1 ∧
      ∀ z ∈ e.source, (e z).val.val = NormedSpace.exp z.val

end Langlands.Endoscopy.Tempered
