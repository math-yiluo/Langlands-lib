import Langlands.Covering.KazhdanPatterson.KPLeviPlaceHecke
import Langlands.Covering.KazhdanPatterson.KPIsotypicHeckeBoundProof

/-! # Smooth models of centralizer factors and Hecke compression -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Langlands.KazhdanPatterson
open Langlands.Analysis Langlands.UnitaryOccurrence _root_.Topology
open scoped _root_.InnerProductSpace

variable {M G E V : Type} [Group M] [Group G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [AddCommGroup V] [Module ℂ V]

/-- The local model has a nonzero intertwiner into the Hilbert space.
No multiplicity bound is imposed. -/
def HasModelMap (τ : Representation ℂ G V) (π : G →* (E →L[ℂ] E)) : Prop :=
  ∃ T : V →ₗ[ℂ] E, T ≠ 0 ∧ ∀ g x, T (τ g x) = π g (T x)

namespace HasModelMap
variable {ρ : Representation ℂ M E} {τ : Representation ℂ G V}
  {j : G →* M} (hn : ∀ m y, ‖ρ m y‖ = ‖y‖) (hi : IsIrreducibleAction ρ)
  (hj : IsCentralizerFactor j)
  (ht : HasModelMap τ ((boundedAction ρ hn).comp j))

include hi hj ht

/-- The closed sum of intertwiner ranges is invariant under both the
local group and its centralizer. -/
theorem dense :
    let π := (boundedAction ρ hn).comp j
    let Hom : Set (V →ₗ[ℂ] E) := {T | ∀ g x, T (τ g x) = π g (T x)}
    (⨆ T ∈ Hom, LinearMap.range T).topologicalClosure = ⊤ := by
  intro π Hom
  let W := ⨆ T ∈ Hom, LinearMap.range T
  have hW := W.isClosed_topologicalClosure
  have hinv (m : M) : ∀ x ∈ W.topologicalClosure, ρ m x ∈ W.topologicalClosure := by
    have hle : W ≤ W.topologicalClosure.comap (ρ m) := by
      obtain ⟨c,hc,z,rfl⟩ := hj m
      refine iSup₂_le fun T hT => ?_
      rintro _ ⟨v,rfl⟩
      let U := (ρ c).comp T
      have hu : U ∈ Hom := by
        intro g x
        change ρ c (T (τ g x)) = ρ (j g) (ρ c (T x))
        rw [hT g x]
        exact DFunLike.congr_fun ((hc g).map ρ).eq (T x)
      change ρ (c * j z) (T v) ∈ W.topologicalClosure
      rw [map_mul]
      apply W.le_topologicalClosure
      apply (le_iSup₂ (f := fun T (_ : T ∈ Hom) => LinearMap.range T) U hu : LinearMap.range U ≤ W)
      exact ⟨τ z v,congrArg (ρ c) (hT z v)⟩
    exact fun _ hx => W.topologicalClosure_minimal hle
      (hW.preimage (boundedAction ρ hn m).continuous) hx
  rcases hi _ hW hinv with h | h
  · obtain ⟨T,ht0,hT⟩ := ht
    have htW : LinearMap.range T ≤ W :=
      le_iSup₂ (f := fun T (_ : T ∈ Hom) => LinearMap.range T) T hT
    exact (ht0 (LinearMap.range_eq_bot.mp (eq_bot_iff.mpr
      (htW.trans (W.le_topologicalClosure.trans h.le))))).elim
  · exact h

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompleteSpace E]

/-- A nonzero fixed space in the ambient action detects a nonzero image
of a fixed vector of the model. -/
theorem exists_fixed (hs : IsSmooth τ) (K : OpenSubgroup G) (hk : IsCompact (K : Set G))
    (hne : fixedSpace ((boundedAction ρ hn).comp j) K.toSubgroup ≠ ⊥) :
    ∃ T : V →ₗ[ℂ] E, (∀ g x, T (τ g x) = ρ (j g) (T x)) ∧
      ∃ v ∈ fixedVectors τ K.toSubgroup, T v ≠ 0 := by
  let π := (boundedAction ρ hn).comp j
  let Hom : Set (V →ₗ[ℂ] E) := {T | ∀ g x, T (τ g x) = π g (T x)}
  let P := proj π K.toSubgroup
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  by_contra! h
  have hz : (⨆ T ∈ Hom, LinearMap.range T).topologicalClosure ≤ LinearMap.ker P.toLinearMap := by
    apply Submodule.topologicalClosure_minimal _ _ P.isClosed_ker
    refine iSup₂_le fun T hT => ?_
    rintro _ ⟨v,rfl⟩
    apply Subtype.ext
    have hu : ∀ g a b, ⟪π g a,π g b⟫_ℂ = ⟪a,b⟫_ℂ := fun g => inner_map_map_of_norm hn (j g)
    exact (map_averageMap hu τ hs K hk T hT v).symm.trans
      (h T hT _ (Compact.averageMap_mem_fixedVectors τ hs K hk v))
  have hd : (⨆ T ∈ Hom, LinearMap.range T).topologicalClosure = ⊤ := dense hn hi hj ht
  have he : P x = 0 := hz (hd.ge (Submodule.mem_top (x := x)))
  exact hx0 ((coe_proj_of_mem (π₁ := π) hx).symm.trans (congrArg Subtype.val he))

theorem small (ha : IsAdmissible τ)
    (hK : ∀ U ∈ 𝓝 (1 : G), ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ (K : Set G) ⊆ U) :
    HasSmallCompressions ((boundedAction ρ hn).comp j) := by
  intro U hU
  obtain ⟨K,hc,hs⟩ := hK U hU
  exact ⟨K.toSubgroup,hs,(kpIsotypicHeckeBound G E ((boundedAction ρ hn).comp j)
    (fun g => inner_map_map_of_norm hn (j g)) V τ ha (dense hn hi hj ht) K hc).1⟩

theorem scalar (ha : IsAdmissible τ) (K : OpenSubgroup G) (hk : IsCompact (K : Set G))
    (hl : Module.finrank ℂ (fixedVectors τ K.toSubgroup) ≤ 1) :
    HasScalarCompression ((boundedAction ρ hn).comp j) K.toSubgroup := by
  obtain ⟨hf,-,hs⟩ := kpIsotypicHeckeBound G E ((boundedAction ρ hn).comp j)
    (fun g => inner_map_map_of_norm hn (j g)) V τ ha (dense hn hi hj ht) K hk
  exact ⟨hf,hs hl⟩

end HasModelMap
end Langlands.KazhdanPatterson
