import Langlands.Endoscopy.Archimedean.CompactOrbits
import Langlands.Representation.Archimedean.CompactWeightedOrbit
import Langlands.Representation.CompactRepresentativeWeights

/-! # Compact averaging that fixes a finite list of types -/

noncomputable section
open MeasureTheory Langlands.Archimedean Langlands.CompactRepresentativeWeights

namespace Langlands.Endoscopy.Archimedean.CompactTransfer

universe u w

/-- A single continuous left finite weight reproduces the prescribed types
in every continuous Banach representation of the ambient group. -/
def CompactReproductionStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (K : Subgroup G) [CompactSpace K]
    (ν : Measure K) [ν.IsHaarMeasure] (Ω : Finset (KType K)),
    ∃ a : C(K, ℂ), a ∈ finiteWeights ∧
    ∀ {E : Type w} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      (π : G →* (E →L[ℂ] E)), IsContinuousRepresentation π →
      ∀ v ∈ typeSum (normCompactRepresentation K π) ↑Ω,
        (∫ k : K, a k • π (k.val⁻¹) v ∂ν) = v

end Langlands.Endoscopy.Archimedean.CompactTransfer
