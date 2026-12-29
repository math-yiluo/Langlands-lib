import Langlands.Stabilization.Local.TwistedExceptional

/-! # Identifying the test restriction at pinned semisimple classes -/

namespace Langlands.Stabilization.Local.Twisted

theorem twistedExceptional : TwistedExceptionalStatement := by
  intro exc F _ _ _ _ _ X t Z _ q
  obtain ⟨empty, dual⟩ := exc X.tests (fun p => q p.val)
  constructor
  · intro ht
    unfold tests exceptional
    rw [ite_eq_right ht, empty]
  · intro ht hq f
    unfold tests exceptional
    rw [ite_eq_left ht, dual]
    constructor
    · rintro hf s hs ⟨η, hη, h⟩
      exact hf (q s) ⟨η, hη, ((hq η hη s hs).mpr h).symm⟩
    · rintro hf _ ⟨η, hη, rfl⟩
      exact hf η hη.1 ⟨η, hη, (hq η hη η hη.1).mp rfl⟩

end Langlands.Stabilization.Local.Twisted
