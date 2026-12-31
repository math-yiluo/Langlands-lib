import Langlands.Representation.CuspidalInduction.FirstCell
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
universe u v w
variable {G : Type u} [Group G] {X : Type v} {V : Type w}
    [AddCommGroup V] [Module κ V] {P Q R : X → Module.End κ V}

structure Refines (P Q : X → Module.End κ V) : Prop where
  take : ∀ x v, Q x (P x v) = Q x v
  stays : ∀ x v, P x (Q x v) = Q x v

namespace Refines
variable (h : Refines P Q)
include h in
theorem smaller (x : X) : LinearMap.range (Q x) ≤ LinearMap.range (P x) := by
  rintro _ ⟨v,rfl⟩
  exact ⟨_,h.stays x v⟩

include h in
theorem finite (fin : ∀ x, FiniteDimensional κ (LinearMap.range (P x))) (x : X) :
    FiniteDimensional κ (LinearMap.range (Q x)) := by
  have := fin x
  exact FiniteDimensional.of_injective (Submodule.inclusion (h.smaller x))
    (Submodule.inclusion_injective (h.smaller x))

include h in
theorem nonzero (nz : ∃ x, Q x ≠ 0) : ∃ x, P x ≠ 0 := by
  obtain ⟨x,hx⟩ := nz
  refine ⟨x,fun he => hx ?_⟩
  apply LinearMap.ext
  intro v
  rw [← h.stays x v,he]
  rfl

include h in
theorem trans (k : Refines Q R) : Refines P R := by
  constructor
  · intro x v
    rw [← k.take, h.take,k.take]
  · intro x v
    rw [← k.stays, h.stays, k.stays]

end Refines
end CuspidalInduction
