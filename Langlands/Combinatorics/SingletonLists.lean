import Mathlib.Data.List.OfFn

/-! # Lists of singletons indexed by a finite ordinal -/

namespace List

/-- Concatenating the singletons of a finite family gives the list of the family. -/
theorem flatten_ofFn_singleton {α : Type*} {d : ℕ} (f : Fin d → α) :
    (List.ofFn fun i => [f i]).flatten = List.ofFn f := by
  induction d with
  | zero => simp
  | succ d ih => simp [List.ofFn_succ, ih]

end List
