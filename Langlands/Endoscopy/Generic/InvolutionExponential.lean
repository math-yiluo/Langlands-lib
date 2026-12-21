import Langlands.HarmonicAnalysis.UnitConjugation.ExponentialChart
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! # Compatible exponential charts for an involution and its fixed group -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open NormedSpace _root_.Topology
universe g h w m t

/-- A split linear realization of the negative anti-automorphism provides
compatible exponential charts. The fixed chart can have target inside any
prescribed open identity neighborhood in the fixed group. -/
def InvolutionExponentialStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [CharZero F] [IsUltrametricDist F]
    {M : Type m} [NormedAddCommGroup M] [NormedSpace F M] [CompleteSpace M]
    {T : Type t} [NormedAddCommGroup T] [NormedSpace F T] [CompleteSpace T]
    {A : Type w} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A]
    {G : Type g} [Group G] [TopologicalSpace G] {H : Type h} [Group H] [TopologicalSpace H]
    (θ : MulAut G) (ι : H →* G) (ρ : G →* A) (i : (M × T) ≃L[F] A) (σ : A →L[F] A),
    IsOpenEmbedding ρ → IsEmbedding ι → (∀ g, θ g = g ↔ ∃ j, ι j = g) →
    σ 1 = 1 → (∀ x y, σ (x * y) = σ y * σ x) → (∀ g, σ (ρ g) = ρ ((θ g)⁻¹)) →
    (∀ y, σ (i y) = -i (-y.1,y.2)) →
    ∃ e : OpenPartialHomeomorph (M × T) G,
      0 ∈ e.source ∧ e 0 = 1 ∧
      (∀ y ∈ e.source, ρ (e y) = exp (i y) ∧ (-y.1,y.2) ∈ e.source ∧ θ (e y) = e (-y.1,y.2)) ∧
      (∀ g : G, ∀ y ∈ e.source, ∀ w ∈ e.source,
        i w = ρ g * i y * ρ g⁻¹ → e w = g * e y * g⁻¹) ∧
      ∀ V : Set H, IsOpen V → 1 ∈ V →
        ∃ f : OpenPartialHomeomorph T H, 0 ∈ f.source ∧ f 0 = 1 ∧ f.target ⊆ V ∧
          ∀ v ∈ f.source, (0,v) ∈ e.source ∧ ι (f v) = e (0,v)

end Langlands.Endoscopy.Generic
