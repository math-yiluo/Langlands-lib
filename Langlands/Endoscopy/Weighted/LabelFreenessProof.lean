import Langlands.Endoscopy.Weighted.LabelFreeness
import Langlands.Ngo.ToralOrbitSum

/-! # Root detection and the stabilizer of a toral label -/

noncomputable section
open Langlands.Endoscopy.Nonstandard

namespace Langlands.Endoscopy.Weighted

variable {D : BasedDatum} {k K : Type*} [Field k] [Field K]

private theorem detects_of_exhaustion {l : ToralLabel D k} {S : Set D.I} (i : D.I) (hi : i ∈ S)
    (h : (∃ (P : GradedField K k) (X : ToralPoint D K), ToralSteps P S X l) ∨
      ∃ V, ToralFlag S V l) : ∃ z ∈ l, z.2 (D.datum.root i) ≠ 0 := by
  induction l generalizing S with
  | nil =>
    have he : S = ∅ := by
      rcases h with ⟨P, X, hx⟩ | ⟨V, hv⟩
      · exact (show X = 0 ∧ S = ∅ from hx).2
      · exact hv
    simp [he] at hi
  | cons z l ih =>
    by_cases hz : z.2 (D.datum.root i) = 0
    · have ht : i ∈ remainingRoots S z.2 := ⟨hi, hz⟩
      suffices ∃ y ∈ l, y.2 (D.datum.root i) ≠ 0 by
        obtain ⟨y, hy, hne⟩ := this
        exact ⟨y, List.mem_cons_of_mem _ hy, hne⟩
      apply ih ht
      rcases h with ⟨P, X, hx⟩ | ⟨V, hv⟩
      · rw [ToralSteps] at hx
        obtain ⟨Y, _, hY⟩ := hx.2
        exact Or.inl ⟨P, Y, hY⟩
      · rw [ToralFlag] at hv
        exact Or.inr ⟨_, hv.2.2.2⟩
    · exact ⟨z, List.mem_cons_self, hz⟩

private theorem fixed_entry {l : ToralLabel D k} {w : D.X ≃ₗ[ℤ] D.X}
    (h : weylLabel w l = l) (z : ℚ × ToralPoint D k) (hz : z ∈ l)
    (x : D.X) : z.2 (w x) = z.2 x := by
  unfold weylLabel at h
  have he : weylPoint w z.2 = z.2 :=
    congrArg Prod.snd (List.map_eq_map_iff.mp (h.trans (List.map_id l).symm) z hz)
  simpa only [weylPoint_apply, LinearEquiv.symm_apply_apply] using
    (LinearMap.congr_fun he (w x)).symm

private theorem detects_free {l : ToralLabel D k} (hl : DetectsRoots l)
    (hu : IsUnit (Nat.card D.datum.weylGroup : k)) {S : Set D.I}
    (w : leviWeyl D S) (hfix : weylLabel w.val l = l) : w = 1 := by
  apply Subtype.ext
  have hw := leviWeyl_le S w.property
  rw [leviWeyl_univ] at hw
  obtain ⟨g, hg⟩ := hw
  by_cases h : g = 1
  · rw [← hg, h, map_one]
    rfl
  obtain ⟨i, hi⟩ := Langlands.Ngo.exists_root_sum_pow_smul_eq_zero D.datum g h
  obtain ⟨z, hz, hne⟩ := hl i
  rw [← hg] at hfix
  have hinv (n : ℕ) (x : D.X) : z.2 (g ^ n • x) = z.2 x := by
    induction n with
    | zero => rw [pow_zero, one_smul]
    | succ n ih =>
      rw [pow_succ', mul_smul]
      exact (fixed_entry hfix z hz _).trans ih
  have he := congrArg z.2 hi
  simp only [map_sum, hinv, Finset.sum_const, Finset.card_range, map_zero, nsmul_eq_mul] at he
  have horder : IsUnit (orderOf g : k) :=
    isUnit_of_dvd_unit (map_dvd (Nat.castRingHom k) (orderOf_dvd_natCard g)) hu
  exact (hne ((mul_eq_zero.mp he).resolve_left horder.ne_zero)).elim

theorem labelFreeness.{s} {D : BasedDatum} {k : Type*} [Field k]
    (l : ToralLabel D k) : LabelFreenessStatement.{s} l := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ P X hx i
    exact detects_of_exhaustion (K := K) i (Set.mem_univ i) (.inl ⟨P, X, hx⟩)
  · intro h i
    exact detects_of_exhaustion (K := k) i (Set.mem_univ i) (.inr ⟨_, h.2.2⟩)
  · intro hu hl S a b he
    apply inv_mul_eq_one.mp
    apply detects_free hl hu
    change weylLabel (a.val⁻¹ * b.val) l = l
    change weylLabel a.val l = weylLabel b.val l at he
    rw [weylLabel_mul, ← he, ← weylLabel_mul, inv_mul_cancel, weylLabel_one]

end Langlands.Endoscopy.Weighted
