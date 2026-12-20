import Langlands.Endoscopy.Generic.CayleySlice

/-! # Twisted descent for involutions in Cayley coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory Filter
open _root_.Polynomial (aeval)
open scoped _root_.Topology

universe g h k

/-- Two Cayley equations and the linear actions in the ambient algebra give
both the twisted pushforward and the pointwise formula for its fibers. -/
def CayleyDescentStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (θ : MulAut G) (ι : H →* G) (V : Set H) (δ : ℝ)
    {F : Type} [NontriviallyNormedField F] [CharZero F]
    (K : Type k) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [Algebra F K]
    {n : ℕ} (r : G →* GeneralLinear n F)
    {M T : Type} [NormedAddCommGroup M] [NormedSpace F M] [IsUltrametricDist M] [ProperSpace M]
    [NormedAddCommGroup T] [NormedSpace F T] [IsUltrametricDist T] [ProperSpace T]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace T] [BorelSpace T]
    {A : Type} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A]
    (e : OpenPartialHomeomorph (M × T) G) (b : OpenPartialHomeomorph T H)
    (ρ : G →* A) (i : M × T →L[F] A) (p : A →L[F] M × T) (σ : A →+ A),
    Continuous θ → Function.Involutive θ → Continuous ι → Function.Injective ι →
    (∀ g, θ g = g ↔ ∃ j, ι j = g) → Function.Injective r →
    (∀ m ∈ V, ∀ z : K, aeval z (r (ι m)).val.charpoly = 0 → ‖z - 1‖ < ‖(2 : K)‖) →
    IsClopen V → (∀ j m : H, j⁻¹ * m * j ∈ V ↔ m ∈ V) → 0 < δ →
    Function.Injective ρ → Function.LeftInverse p i →
    0 ∈ e.source → e 0 = 1 → 0 ∈ b.source → b 0 = 1 →
    (∀ᶠ v in 𝓝 (0 : M × T), ρ (e v) * (1 - i v) = 1 + i v) →
    (∀ᶠ y in 𝓝 (0 : T), ρ (ι (b y)) * (1 - i (0,y)) = 1 + i (0,y)) →
    σ 1 = 1 → (∀ a d, σ (a * d) = σ d * σ a) →
    (∀ g, σ (ρ g) = ρ ((θ g)⁻¹)) → (∀ x, σ (i (x,0)) = i (x,0)) →
    (∀ m ∈ V, ∃ (C : M ≃L[F] M) (L : T →L[F] T),
      (∀ x, ρ ((ι m)⁻¹) * i (x,0) * ρ (ι m) = i (C x - x,0)) ∧
      (∀ z, ρ ((ι m)⁻¹) * i (0,z) * ρ (ι m) = i (0,L z)) ∧
      (addEquivAddHaarChar C.toContinuousAddEquiv : ℝ) = δ) →
    ∃ P, IsTwistedPush μ ν θ ι V P ∧ TwistedFibers ν θ ι V δ P

end Langlands.Endoscopy.Generic
