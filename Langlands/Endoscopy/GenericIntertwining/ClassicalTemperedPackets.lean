import Langlands.Endoscopy.GenericIntertwining.ClassicalPacketOccurrence
import Langlands.Endoscopy.Classification.LocalPacketTemperedness

/-! # Tempered packets in lower degree with the component criterion

`PacketTable.TemperedSubset` asks every member of a packet to be tempered in the sense of
`LocalGroup.Tempered`, with the full centre. For a group with two components whose identity
component is a torus, such as the split `O₂`, the module
`Langlands.Endoscopy.Classification.LocalPacketTemperedness` replaces this by unitarity
(`LocalGroup.ComponentTempered`). `ComponentTemperedSubset` is `TemperedSubset` with that
criterion, and `ComponentTemperedPacketsBelow L N` is `TemperedPacketsBelow L N` with
`ComponentTemperedSubset` in place of `TemperedSubset`. Away from that case the two notions
agree (`componentTemperedSubset_iff_temperedSubset`).
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.Endoscopy.Classification Langlands.Endoscopy.Parameter

universe u v w i g r o a

/-- `PacketTable.TemperedSubset` with `LocalGroup.ComponentTempered` in place of
`LocalGroup.Tempered`: every class in the support of the packet of `x` is tempered in the
component sense, the map from occurrences to the support is bijective, and the pairing of
the occurrences factors through a character labeling of the support. -/
def ComponentTemperedSubset {W : Type u} [Group W] [TopologicalSpace W]
    {K : Option (Quadratic W)} (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) : Prop :=
  (∀ c ∈ (B.packet x).Support, (B.group x).ComponentTempered c) ∧
    Function.Bijective (B.packet x).toSupport ∧
      ∃ χ : (B.packet x).Support → AddChar (B.P x).family.Full ℂ,
        ∀ j, χ ((B.packet x).toSupport j) = (B.packet x).pairing j

/-- If the group of the key is not a torus extended by a group of order two, the component
criterion is the usual one, and `ComponentTemperedSubset` is `TemperedSubset`. -/
theorem componentTemperedSubset_iff_temperedSubset {W : Type u} [Group W]
    [TopologicalSpace W] {K : Option (Quadratic W)} (B : PacketTable.{u,v,w,i,g,r,o} K)
    (x : Key K) (h : ¬ (B.group x).AbelianIndexTwo) :
    ComponentTemperedSubset B x ↔ B.TemperedSubset x := by
  unfold ComponentTemperedSubset PacketTable.TemperedSubset
  simp only [(B.group x).componentTempered_iff_modCenter h]

/-- The tempered input of Arthur's Theorem 1.5.1 for the local system `L` in all degrees
below `N`, with the component criterion of temperedness: for every index `H` of degree
`< N` and every tempered parameter `φ` of `H`, the character relations `L.Character H φ`
hold and the packet of `φ` satisfies `ComponentTemperedSubset`. -/
def ComponentTemperedPacketsBelow {W : Type u} [Group W] [TopologicalSpace W]
    (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (N : ℕ) : Prop :=
  ∀ H : Index (Quadratic W), H.degree < N → ∀ φ : H.Param, H.Tempered φ →
    L.Character H φ ∧ ComponentTemperedSubset (L.table H.extension) (H.key φ)

end Langlands.Endoscopy.GenericIntertwining
