import Langlands.Endoscopy.GenericIntertwining.JacquetNaturalityStatement

/-! # Proof of naturality of the Jacquet functional

Lift a section for `π' 0` to a flat family, push it through `e` and compare
the two analytic families with `JacquetCell.Continues.eval_zero`.
-/

namespace Langlands.Endoscopy.GenericIntertwining

universe u v v'

/-- Naturality of the Jacquet functional at parameter zero. -/
theorem jacquetNaturality : JacquetNaturalityStatement.{u, v, v'} := by
  intro G _ _ _ _ _ V _ _ V' _ _ U c χ D K π π' ω ω' Ω Ω' S A S' A' e h h' hS hA hconst hω
  apply LinearMap.ext
  intro f₀
  obtain ⟨f, hf, rfl⟩ := h'.lifts f₀
  have hωz : ∀ z v, ω (e z v) = ω' v := fun z v => by
    rw [hconst z]
    exact LinearMap.congr_fun hω v
  let g : ∀ z, D.sections (π z) := fun z => D.map (e z) (f z)
  have hg : Flat D K π g := by
    intro z k hk
    simp only [g, Parabolic.map_eval]
    rw [hf z k hk, hconst z]
  have hint : ∀ z, c.integrand χ D (π z) ω (g z) = c.integrand χ D (π' z) ω' (f z) := by
    intro z
    funext n
    simp only [JacquetCell.integrand, g, Parabolic.map_eval, hωz]
  exact h.eval_zero hg ((h'.analytic f hf).mono hS) fun z hz => by
    rw [JacquetCell.HasIntegral, hint z]
    exact h'.integral z (hA hz) (f z)

end Langlands.Endoscopy.GenericIntertwining
