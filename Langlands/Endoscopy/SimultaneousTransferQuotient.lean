import Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.SimultaneousTransfer

universe u v

namespace Tests

variable (A : Tests.{u,v})

/-- The tests representing zero are precisely the joint kernel of the orbital forms. -/
theorem ker_classOf : LinearMap.ker A.classOf = A.kernel :=
  Submodule.ker_mkQ A.kernel

theorem classOf_eq_iff (f g : A.Test) :
    A.classOf f = A.classOf g ↔ ∀ i, A.orbital i f = A.orbital i g := by
  rw [← LinearMap.sub_mem_ker_iff, A.ker_classOf, kernel, Submodule.mem_iInf]
  simp only [LinearMap.sub_mem_ker_iff]

end Tests

/-- The orbital forms detect equality of classes and separate the quotient. -/
theorem orbitalQuotient : QuotientStatement.{u,v} := by
  intro A
  refine ⟨A.classOf_eq_iff, ?_⟩
  intro x y
  obtain ⟨f, rfl⟩ := A.kernel.mkQ_surjective x
  obtain ⟨g, rfl⟩ := A.kernel.mkQ_surjective y
  exact (A.classOf_eq_iff f g).mpr

end Langlands.Endoscopy.SimultaneousTransfer
