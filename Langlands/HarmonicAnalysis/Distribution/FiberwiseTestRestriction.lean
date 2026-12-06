import Langlands.HarmonicAnalysis.Distribution.ClopenCutoff
import Langlands.HarmonicAnalysis.RowTensorDecompositionProof

namespace Langlands.HarmonicAnalysis.SchwartzBruhat

open Function Set Hecke.TestFunction
open scoped Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Parameters whose fibers meet the nonzero set of `f` only in `U`. -/
def testRestrictionDomain (p : X → Y) (U : Set X) (f : SchwartzBruhat X) : Set Y :=
  (p '' (Function.support f \ U))ᶜ

theorem isOpen_testRestrictionDomain [T2Space Y] {p : X → Y} (hp : Continuous p)
    {U : Set X} (hU : IsOpen U) (f : SchwartzBruhat X) :
    IsOpen (testRestrictionDomain p U f) := by
  have hK : IsCompact (Function.support f \ U) := (isCompact_support f).diff hU
  exact (hK.image hp).isClosed.isOpen_compl

/-- Near a parameter where the support lies in the open subset along the fiber,
one test on that open subset agrees, after extension by zero, on every nearby fiber. -/
theorem exists_testRestrictionNear [T2Space X] [T2Space Y] [LocallyCompactSpace Y]
    [TotallyDisconnectedSpace Y] {p : X → Y} (hp : Continuous p)
    {U : Set X} (hU : IsOpen U) (f : SchwartzBruhat X)
    {y : Y} (hy : y ∈ testRestrictionDomain p U f) :
    ∃ W : Set Y, IsClopen W ∧ y ∈ W ∧ ∃ g : SchwartzBruhat U,
      ∀ x : X, p x ∈ W → extendZero hU g x = f x := by
  obtain ⟨W, _, hW, hyW, hWsub⟩ :=
    exists_compact_clopen ((isOpen_testRestrictionDomain hp hU f).mem_nhds hy)
  let C := (p ⁻¹' W) ∩ Function.support f
  have hC : IsClopen C := (hW.preimage hp).inter (isClopen_support f)
  have hCU : C ⊆ U := by
    intro x hx
    by_contra hxu
    exact (hWsub hx.1) ⟨x, ⟨hx.2, hxu⟩, rfl⟩
  refine ⟨W, hW, hyW, clopenCutoff hC hCU f, ?_⟩
  intro x hx
  by_cases hxC : x ∈ C
  · rw [extendZero_apply_of_mem _ _ (hCU hxC)]
    exact clopenCutoff_apply_of_mem _ _ _ _ hxC
  · have hfx : f x = 0 := by
      by_contra hfx
      exact hxC ⟨hx, hfx⟩
    by_cases hxU : x ∈ U
    · rw [extendZero_apply_of_mem _ _ hxU, clopenCutoff_apply_of_not_mem _ _ _ _ hxC, hfx]
    · rw [extendZero_apply_of_not_mem _ _ hxU, hfx]

end Langlands.HarmonicAnalysis.SchwartzBruhat
