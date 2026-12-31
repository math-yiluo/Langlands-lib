import Langlands.Representation.CuspidalInduction.PatchSegments
/-! Select actual points, with optional extra local constraints. The
whole carrier of each point is independent of the sufficiently short
subsegment used to select it. -/
noncomputable section
namespace CuspidalInduction.Patches
open Langlands.Topology.Polyhedral Filter Topology AffineMap
universe u v w
variable {X : Type u} [PartialOrder X] {T : Type v} [TopologicalSpace T] [T2Space T]
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {cell : T → X} {line : T → T → ℝ → T}
    (A : Patches cell line E) (whole : A.Whole) (cont : ∀ M ∈ A.pieces, ContinuousOn M.f M.K.support)
    (fin : FiniteCells cell)

include A whole in
omit [TopologicalSpace T] [T2Space T] in
theorem diagonal (x : T) (r : ℝ) (h : r ∈ Set.Icc (0:ℝ) 1) : line x x r = x := by
  obtain ⟨M,_,v,hv,_,_,rfl,_⟩ := A.coordinates whole x x
  rw [← M.straight v hv v hv r h,lineMap_same]
  rfl

theorem choose_first (good : T → T → T → Prop)
    (small : ∀ x z, x ≠ z → ∀ᶠ r : ℝ in 𝓝[>] 0, good x z (line x z r)) :
    ∃ first, FirstGerms (A.strata whole cont fin) (alongSegment line) first ∧
      (∀ x, first x x = x) ∧ ∀ x z, x ≠ z → good x z (first x z) := by
  have choose (x z : T) : ∃ r : ℝ, r ∈ Set.Ioo (0:ℝ) 1 ∧
      (x ≠ z → good x z (line x z r)) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, cell (line x z t) = cell (line x z r) := by
    obtain ⟨c,hc⟩ := A.first_label whole x z
    have add : ∀ᶠ t : ℝ in 𝓝[>] 0, x ≠ z → good x z (line x z t) := by
      by_cases ne : x = z
      · exact Eventually.of_forall fun _ hn => (hn ne).elim
      exact (small x z ne).mono fun _ ht _ => ht
    obtain ⟨r,hr,ok,eq⟩ := (Patch.small_pos.and (add.and hc)).exists
    exact ⟨r,hr,ok,hc.mono fun _ h => h.trans eq.symm⟩
  let t := fun x z => (choose x z).choose
  let first := fun x z => line x z (t x z)
  have small' (x z) : t x z ∈ Set.Icc (0:ℝ) 1 :=
    Set.Ioo_subset_Icc_self (choose x z).choose_spec.1
  have hit (x z) : ∀ᶠ r : ℝ in 𝓝[>] 0, line x z r ∈ (A.strata whole cont fin).cell (first x z) :=
    (choose x z).choose_spec.2.2
  exact ⟨first,(A.segments whole cont).first_germs hit (A.all_faces whole cont fin)
    (fun x z => ⟨_,small' x z,rfl⟩),fun x => A.diagonal whole x _ (small' x x),
    fun x z => (choose x z).choose_spec.2.1⟩

theorem germs :
    ∃ first, FirstGerms (A.strata whole cont fin) (alongSegment line) first ∧
      ∀ x, first x x = x := by
  obtain ⟨f,hf,h,_⟩ := A.choose_first whole cont fin (fun _ _ _ => True)
    (fun _ _ _ => Eventually.of_forall fun _ => trivial)
  exact ⟨f,hf,h⟩

end CuspidalInduction.Patches
