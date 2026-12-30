import Langlands.Endoscopy.Tempered.EvenParabolicSignStatement
import Langlands.Endoscopy.CoTempered.EvenSystem
import Langlands.Representation.Aubert.Twisted.Extension

/-! # Component character of a full even orthogonal parabolic -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification ClassicalTits EvenOrthogonal.MatrixModel
open scoped Classical Langlands.PadicField.CanonicalLocalField ClassicalTits.Even.PadicFull

universe u g

private theorem fullBlock_component {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {m : ℕ} {d : F.Carrierˣ} {s : EvenOrthogonal.StandardFlag m d}
    (hs : s.wing = none ∨ s.cuts.last = m)
    {α : (s.cuts.Blocks F.Carrier × Even.fullPoints (m - s.cuts.last) d) →* Even.fullM s}
    (hα : IsFullBlockLeviProduct F s α) (a : s.cuts.Blocks F.Carrier)
    (h : Even.fullPoints (m - s.cuts.last) d) :
    (α (a, h)).val ∈ Even.special m d ↔ h ∈ Even.special (m - s.cuts.last) d := by
  let T := Even.FullLevi.stableProduct s hs
  have he : α (a, h) = T.equiv (a, h) := by
    obtain ⟨k, rfl⟩ := (Even.FullLevi.chart F _ d).surjective h
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    apply Matrix.ext
    intro i j
    obtain ⟨i, rfl⟩ := (Comparison.coordEquiv m).surjective i
    obtain ⟨j, rfl⟩ := (Comparison.coordEquiv m).surjective j
    have hentry := T.entry a (Even.FullLevi.chart F _ d k) i j
    rw [MulEquiv.symm_apply_apply] at hentry
    exact (hα a k i j).trans hentry.symm
  rw [he]
  exact T.component a h

/-- The residual component detects the determinant throughout the parabolic. -/
theorem evenParabolicSign : EvenParabolicSignStatement.{u, g} := by
  intro p hp F m d G H M _ _ P e he s hP hc
  constructor
  · let I := Even.FullSystem.index m d
    refine ⟨I.character.comp e.toMonoidHom, fun z => ?_⟩
    change (I.character (e z) : ℂ) = _
    by_cases hz : z ∈ G.identity
    · rw [ite_eq_left hz, I.character_of_mem ((he z).mp hz)]
      rfl
    · rw [ite_eq_right hz, I.character_of_not_mem (mt (he z).mpr hz)]
      rfl
  intro χ hχ
  constructor
  · apply χ.ker.isOpen_of_openSubgroup (U := G.identity)
    intro z hz
    exact Units.ext ((hχ z).trans (ite_eq_left hz))
  intro t
  have ht : t.val ∈ G.identity ↔ (P.project t).2 ∈ H.identity := by
    rw [he]
    rcases hc with ⟨hw, hl, hH⟩ | ⟨hs, i, α, hi, hα, hm⟩
    · rw [Subsingleton.elim (P.project t).2 (1 : H.X)]
      exact iff_of_true (Even.fullP_le_special_full s hw hl (hP t)) H.identity.one_mem
    · obtain ⟨a, ha⟩ := hm t
      have hn := Even.fullN_le_special s
        ((Even.fullParabolicStatement F m d s).1.projection_inv_mul_mem ⟨e t.val, hP t⟩)
      rw [ha] at hn
      rw [hi, ← fullBlock_component hs hα a]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · exact (Even.special m d).inv_mem_iff.mp
          (((Even.special m d).mul_mem_cancel_right h).mp hn)
      · exact ((Even.special m d).mul_mem_cancel_left ((Even.special m d).inv_mem h)).mp hn
  simp only [hχ, ht]

end Langlands.Endoscopy.Tempered
