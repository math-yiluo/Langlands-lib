import Langlands.Endoscopy.SimultaneousTransfer
import Langlands.Endoscopy.SimultaneousTransferQuotient

namespace Langlands.Endoscopy.SimultaneousTransfer

universe u v

namespace Matching

variable {A B : Tests.{u,v}} {m : Matching A B}

/-- Under stable determination, the selected evaluations separate stable classes. -/
theorem Determines.eq_of_eval_eq (hd : m.Determines) {x y : B.Q}
    (h : ∀ j : m.regular, B.eval j.val x = B.eval j.val y) : x = y := by
  obtain ⟨f, rfl⟩ := B.kernel.mkQ_surjective x
  obtain ⟨g, rfl⟩ := B.kernel.mkQ_surjective y
  change B.classOf f = B.classOf g
  rw [← LinearMap.sub_mem_ker_iff, B.ker_classOf]
  apply hd
  intro j
  rw [map_sub, sub_eq_zero]
  exact h j

/-- Every matching row annihilates the joint source kernel. -/
theorem kernel_le_ker_row (m : Matching A B) (j : m.regular) :
    A.kernel ≤ LinearMap.ker (m.row j) := by
  intro f hf
  rw [Tests.kernel, Submodule.mem_iInf] at hf
  have h (i : A.Index) : A.orbital i f = 0 := hf i
  rw [LinearMap.mem_ker, row, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [LinearMap.smul_apply, h i, smul_zero]

end Matching

/-- Single-datum matching and stable determination give a unique linear transfer on classes. -/
theorem transferDescent : TransferDescentStatement.{u,v} := by
  intro A B m hex hd
  let t (f : A.Test) := B.classOf (hex f).choose
  have ht (f : A.Test) (j : m.regular) : B.eval j.val (t f) = m.row j f :=
    (hex f).choose_spec j
  let L : A.Test →ₗ[ℂ] B.Q := {
    toFun := t
    map_add' := by
      intro f g
      apply hd.eq_of_eval_eq
      intro j
      rw [ht, map_add, map_add, ht, ht]
    map_smul' := by
      intro c f
      change t (c • f) = c • t f
      apply hd.eq_of_eval_eq
      intro j
      rw [ht, map_smul, map_smul, ht]
  }
  have hL : A.kernel ≤ LinearMap.ker L := by
    intro f hf
    change t f = 0
    apply hd.eq_of_eval_eq
    intro j
    rw [ht, map_zero]
    exact m.kernel_le_ker_row j hf
  refine ⟨A.kernel.liftQ L hL, ht, ?_⟩
  intro S hS
  apply LinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := A.kernel.mkQ_surjective x
  exact hd.eq_of_eval_eq fun j => (hS f j).trans (ht f j).symm

end Langlands.Endoscopy.SimultaneousTransfer
