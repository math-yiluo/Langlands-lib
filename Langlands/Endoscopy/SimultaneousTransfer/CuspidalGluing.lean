import Langlands.Endoscopy.SimultaneousTransfer.Elliptic
import Langlands.Endoscopy.SimultaneousTransfer.TransferDescent

namespace Langlands.Endoscopy.SimultaneousTransfer

universe u v w z

/-- Glue the local solutions on the support of a stable cuspidal family. -/
theorem Diagram.LocalComparison.exists_matching_test {D : Diagram.{u,v,w}} {m : D.Rows}
    {Ω : Type z} [TopologicalSpace Ω] {π : D.Regular m → Option Ω}
    (h : D.LocalComparison m π) {y : D.Elliptic} (hy : y ∈ D.cuspidalTarget) :
    ∃ f, D.source.classOf f ∈ D.cuspidal ∧
      ∀ j, D.regularRow m j f = D.regularEval m j y := by
  classical
  obtain ⟨K, hK, hsupp⟩ := h.support y hy
  choose U hmem hopen hcompact hsol using h.germs y hy
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hopen fun η _ => Set.mem_iUnion.mpr ⟨η, hmem η⟩
  -- The accumulated test has zero rows outside the union of the chosen patches.
  have glue (t : Finset Ω) : ∃ f, D.source.classOf f ∈ D.cuspidal ∧
      ∀ j, D.regularRow m j f =
        if ∃ η ∈ t, D.over m π (U η) j then D.regularEval m j y else 0 := by
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨0, ?_, fun j => by simp⟩
      rw [map_zero]
      exact D.cuspidal.zero_mem
    | @insert η t _ ih =>
      obtain ⟨f, hf, hrows⟩ := ih
      obtain ⟨g, hg, hmatch⟩ := hsol η
      have hdiff : D.source.classOf (g - f) ∈ D.cuspidal := by
        rw [map_sub]
        exact D.cuspidal.sub_mem hg hf
      obtain ⟨c, hc, hcut⟩ := h.cutoff (g - f) hdiff (U η) (hopen η) (hcompact η)
      refine ⟨c + f, ?_, fun j => ?_⟩
      · rw [map_add]
        exact D.cuspidal.add_mem hc hf
      · rw [map_add]
        by_cases hj : D.over m π (U η) j
        · rw [(hcut j).1 hj, map_sub, sub_add_cancel, hmatch j hj]
          exact (ite_eq_left ⟨η, Finset.mem_insert_self η t, hj⟩).symm
        · rw [(hcut j).2 hj, zero_add]
          simpa only [Finset.exists_mem_insert, hj, false_or] using hrows j
  obtain ⟨f, hf, hrows⟩ := glue s
  refine ⟨f, hf, fun j => ?_⟩
  rw [hrows]
  by_cases hj : D.regularEval m j y = 0
  · simp [hj]
  · obtain ⟨ξ, hξ, hπ⟩ := hsupp j hj
    obtain ⟨η, hη, hξη⟩ := Set.mem_iUnion₂.mp (hs hξ)
    exact ite_eq_left ⟨η, hη, ξ, hξη, hπ⟩

/-- Every automorphism-fixed stable cuspidal family is the transfer of a cuspidal class
under local comparison and stable determination. -/
theorem cuspidalGluing : CuspidalGluingStatement.{u,v,w,z} := by
  intro D m Ω _ π h hd T hT y hy
  obtain ⟨f, hf, hrows⟩ := h.exists_matching_test hy
  refine ⟨D.source.classOf f, hf, ?_⟩
  funext e
  apply (hd e).eq_of_eval_eq
  intro j
  exact (hT e f j).trans (hrows ⟨e, j⟩)

end Langlands.Endoscopy.SimultaneousTransfer
