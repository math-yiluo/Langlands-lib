import Langlands.Endoscopy.CoTempered.HNTRuns

/-! # Iterating the highest left derivatives on doubled translates -/

namespace Langlands.Endoscopy.CoTempered
open Langlands.MoeglinWaldspurger MixedPoints HNTRuns
universe u v

/-- The two derivative strings follow by induction from the one-step rule. -/
theorem hntRuns : HNTRunsStatement.{u,v} := by
  intro hMixed p inst F T ρ x a c r
  constructor
  · intro k l y hbound horders
    induction l generalizing y a with
    | zero => trivial
    | succ l ih =>
      obtain ⟨horder, hrest⟩ := horders
      refine ⟨leftDerivative a y + doubled c r, ?_, ih _ _ (by omega) hrest⟩
      rw [← horder]
      exact (hMixed F T ρ x a c r).1 y (by omega)
  · intro l hl hvanish
    induction l generalizing c r with
    | zero => trivial
    | succ l ih =>
      refine ⟨a + doubled (c + 1) (r - 1), ?_, ih (c + 1) (r - 1) (by omega) ?_⟩
      · intro i j π π'
        simpa using ((hMixed F T ρ x a c r).2 (l + 1) hl hvanish).2 0 (by omega) π π'
      · exact fun y hy => hvanish y (by omega)

end Langlands.Endoscopy.CoTempered
