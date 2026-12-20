import Langlands.Representation.Smooth.AdmissibleCountableDimensionStatement
import Langlands.Topology.LocallyProfiniteProof

/-! # Proof that admissible representations have at most countable dimension -/

namespace Langlands
open Filter _root_.Topology

universe u v

/-- An admissible complex representation of a first-countable, Hausdorff, locally compact,
totally disconnected topological group has at most countable algebraic dimension. -/
theorem admissibleCountableDimension : AdmissibleCountableDimensionStatement.{u, v} := by
  intro G _ _ _ _ _ _ _ V _ _ ρ hadm
  classical
  obtain ⟨N, hN⟩ := (𝓝 (1 : G)).exists_antitone_basis
  have hvd := (Langlands.Topology.LocallyProfiniteProof.vanDantzig G).mp
    Langlands.Topology.isLocallyProfinite_of_mathlib
  have hK : ∀ n, ∃ H : OpenSubgroup G, (H : Set G) ⊆ N n := fun n => by
    obtain ⟨H, -, hH⟩ := hvd.2 (N n) (hN.mem n)
    exact ⟨H, hH⟩
  choose K hKN using hK
  have hfg : ∀ n, (fixedVectors ρ (K n).toSubgroup).FG := fun n =>
    Module.Finite.iff_fg.mp (hadm.2 (K n))
  choose t ht using hfg
  let S : Set V := ⋃ n, (t n : Set V)
  have hS : S.Countable := Set.countable_iUnion fun n => (t n).finite_toSet.countable
  have hspan : Submodule.span ℂ S = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨U, hU⟩ := hadm.1 v
    obtain ⟨n, -, hn⟩ := hN.toHasBasis.mem_iff.mp U.mem_nhds_one
    have hv : v ∈ fixedVectors ρ (K n).toSubgroup := by
      rw [fixedVectors, Representation.mem_invariants] at hU ⊢
      intro k
      exact hU ⟨k.1, hn (hKN n k.2)⟩
    rw [← ht n] at hv
    exact Submodule.span_mono (Set.subset_iUnion (fun n => (t n : Set V)) n) hv
  calc Module.rank ℂ V = Module.rank ℂ (⊤ : Submodule ℂ V) := (rank_top ℂ V).symm
    _ = Module.rank ℂ (Submodule.span ℂ S) := by rw [hspan]
    _ ≤ Cardinal.mk S := rank_span_le _
    _ ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr hS.to_subtype

end Langlands
