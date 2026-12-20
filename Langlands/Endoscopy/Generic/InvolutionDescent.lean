import Langlands.Endoscopy.Generic.CompactFiber
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! # Twisted descent in a finite-dimensional algebra with involution -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory _root_.Topology _root_.Polynomial
universe g h k

/-- On a conjugation-stable clopen set in the fixed group satisfying the spectral
bound for left multiplication, the twisted pushforward exists and has fiber
factor given by the dimension of the self-adjoint subspace. -/
def InvolutionDescentStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (θ : MulAut G) (ι : H →* G) (V : Set H)
    {F : Type} [NontriviallyNormedField F] [CharZero F] [ProperSpace F] [IsUltrametricDist F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (K : Type k) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [NormedAlgebra F K]
    {A : Type} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
    (ρ : G →* A) (σ : A →ₗ[F] A),
    IsOpenEmbedding ρ → IsEmbedding ι → (∀ g, θ g = g ↔ ∃ j, ι j = g) →
    σ 1 = 1 → (∀ a b, σ (a * b) = σ b * σ a) → Function.Involutive σ →
    (∀ g, σ (ρ g) = ρ ((θ g)⁻¹)) →
    IsClopen V → (∀ j m : H, j⁻¹ * m * j ∈ V ↔ m ∈ V) →
    (∀ m ∈ V, ∀ z : K,
      aeval z (Algebra.leftMulMatrix (Module.finBasis F A) (ρ (ι m))).charpoly = 0 →
        ‖z - 1‖ < ‖(2 : K)‖) →
    let d := Module.finrank F (LinearMap.ker (σ - LinearMap.id))
    let δ := (distribHaarChar F (Units.mk0 (2 : F) two_ne_zero) : ℝ) ^ d
    ∃ P, IsTwistedPush μ ν θ ι V P ∧ TwistedFibers ν θ ι V δ P

end Langlands.Endoscopy.Generic
