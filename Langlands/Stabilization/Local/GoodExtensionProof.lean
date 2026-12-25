import Langlands.Stabilization.Local.CompositumDegree
import Langlands.Stabilization.Local.FullLocalDegree
import Langlands.Stabilization.Local.SplitAuxiliaryProof

/-! # Construction of good extensions at a nonempty family of places -/

open Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped NumberField.LiesOver Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Local.GoodExtension

universe u

/-- Replicate the selected places by a split extension and retain the
degree of the splitting field by the local degree calculation at one copy. -/
theorem good : Statement.{u} := by
  classical
  intro F E _ _ _ _ _ _ S T n hn hf hi
  obtain ⟨K, _, _, _, _, hk, hs, ht⟩ := SplitAuxiliary.split F S (n + 1)
  obtain ⟨L, _, _, _, _, _, _, _, _, hadj, hb⟩ := compositum F E K
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, L,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hadj, ?_, ?_, ?_⟩
  · rcases hn with ⟨v, hv⟩ | ⟨v, hv⟩
    · obtain ⟨w⟩ : Nonempty (FinitePlacesAbove K v) :=
        Fintype.card_pos_iff.mp (by rw [(hs v hv).1]; omega)
      exact (finite_full hb v (hf v hv) w ((hs v hv).2 w)).1
    · obtain ⟨w⟩ : Nonempty (InfinitePlacesAbove K v) :=
        Fintype.card_pos_iff.mp (by rw [(ht v).1]; omega)
      exact (infinite_full hb v (hi v hv) w ((ht v).2 w)).1
  · intro v hv
    refine ⟨Function.Embedding.nonempty_of_card_le ?_, fun w =>
      ⟨(hs v hv).2 w, (finite_full hb v (hf v hv) w ((hs v hv).2 w)).2⟩⟩
    rw [Fintype.card_fin, (hs v hv).1]
    exact (Nat.le_succ _).trans hk
  · intro v hv
    refine ⟨Function.Embedding.nonempty_of_card_le ?_, fun w =>
      ⟨(ht v).2 w, (infinite_full hb v (hi v hv) w ((ht v).2 w)).2⟩⟩
    rw [Fintype.card_fin, (ht v).1]
    exact (Nat.le_succ _).trans hk

end Langlands.Stabilization.Local.GoodExtension
