import Langlands.Endoscopy.Generic.CompactFiber

/-! # Twisted descent from volumes of compact open pieces -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis MeasureTheory

universe g h

/-- A compact open set can be cut into compact open pieces meeting the
fibers in cosets of known volume. The images need not be disjoint. -/
def FiberVolumes {X Y H : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [Group H] [TopologicalSpace H] [MeasurableSpace H]
    (α : Measure X) (μ : Measure Y) (ν : Measure H) (D : Set X)
    (p : X → Y) (a : X → H → X) (δ : ℝ) : Prop :=
  ∀ K : Set X, IsClopen K → IsCompact K → K ⊆ D →
    ∃ S : Finset (Set X), K = ⋃ W ∈ S, W ∧ (S : Set (Set X)).PairwiseDisjoint id ∧
    ∀ W ∈ S, IsClopen W ∧ IsCompact W ∧ IsOpen (p '' W) ∧
      ∃ J : OpenSubgroup H, IsCompact (J : Set H) ∧
        (∀ x ∈ W, ∀ j, a x j ∈ W ↔ j ∈ J) ∧
        ν.real (J : Set H) * μ.real (p '' W) = δ * α.real W

/-- When the fibers are the indicated orbits and have the given volume
comparison, tensor pushforward exists with the pointwise fiber formula. -/
def TwistedSubmersionStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [SecondCountableTopology H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure]
    (θ : MulAut G) (ι : H →* G) (V : Set H) (δ : ℝ),
    let D : Set (G × H) := Set.univ ×ˢ V
    let p := fun z : G × H => z.1 * ι z.2 * (θ z.1)⁻¹
    let a := fun (z : G × H) (j : H) => (z.1 * ι j, j⁻¹ * z.2 * j)
    Continuous θ → Continuous ι → (∀ m, θ (ι m) = ι m) →
    IsClopen V → (∀ j m : H, j⁻¹ * m * j ∈ V ↔ m ∈ V) → 0 < δ →
    (∀ x ∈ D, ∀ y ∈ D, p x = p y → ∃ j, a x j = y) →
    FiberVolumes (μ.prod ν) μ ν D p a δ →
    ∃ P, IsTwistedPush μ ν θ ι V P ∧ TwistedFibers ν θ ι V δ P

end Langlands.Endoscopy.Generic
