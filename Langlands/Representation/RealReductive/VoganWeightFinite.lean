import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Basic.Finite.Prod
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith

/-! # Termination of descent with finitely many tests and increments -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution.WeightCone
universe u v
variable {E : Type u} {A : Type v} {R : Finset E} {Δ : Set ℝ}

/-- The new scores stay below or at the old peak, attaining it only at old
maximizers and losing it at the specified maximizer. -/
structure PeakStep (R : Finset E) (Δ : Set ℝ) (f g : E → ℝ) (x : E) : Prop where
  change : ∀ y ∈ R, f y - g y ∈ Δ
  bound : ∀ y ∈ R, g y ≤ f x
  equality : ∀ y ∈ R, g y = f x → f y = f x
  strict : g x < f x

private theorem finite_drops (hΔ : Δ.Finite) (s : A → E → ℝ) (g : A → A)
    (hd : ∀ a, ∀ y ∈ R, s a y - s (g a) y ∈ Δ) (N : ℕ) :
    ∃ D : Set ℝ, D.Finite ∧ ∀ n ≤ N, ∀ a, ∀ y ∈ R, s a y - s (g^[n] a) y ∈ D := by
  induction N with
  | zero =>
    refine ⟨{0},Set.finite_singleton _,?_⟩
    intro n hn a y _
    simp [Nat.eq_zero_of_le_zero hn]
  | succ N ih =>
    obtain ⟨D,hD,h⟩ := ih
    refine ⟨D ∪ Set.image2 (· + ·) Δ D,hD.union (hΔ.image2 _ hD),?_⟩
    intro n hn a y hy
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · exact Or.inl (h 0 (Nat.zero_le _) a y hy)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn'.ne'
    right
    refine ⟨_,hd a y hy,_,h k (Nat.le_of_succ_le_succ hn) (g a) y hy,?_⟩
    rw [Function.iterate_succ_apply]
    exact sub_add_sub_cancel _ _ _

private theorem gap (hΔ : Δ.Finite) : ∃ ε : ℝ, 0 < ε ∧ ∀ d ∈ Δ, 0 < d → ε ≤ d := by
  let D := insert 1 (Δ ∩ Set.Ioi 0)
  have hD : D.Finite := (hΔ.inter_of_left _).insert _
  obtain ⟨ε,hε,hmin⟩ := Set.exists_min_image D id hD ⟨1,Set.mem_insert _ _⟩
  refine ⟨ε,?_,fun d hd hp => hmin d (Or.inr ⟨hd,hp⟩)⟩
  rcases hε with rfl | hε
  · exact zero_lt_one
  · exact hε.2

/-- The scores may range over an arbitrary nonempty family. If at each
positive peak a step is possible with changes in a fixed finite set, some
member of the family is nonpositive at all tests. -/
theorem exists_nonpositive [Nonempty A] (s : A → E → ℝ) (hΔ : Δ.Finite)
    (step : ∀ a, ∀ x ∈ R, 0 < s a x → (∀ y ∈ R, s a y ≤ s a x) →
      ∃ a', PeakStep R Δ (s a) (s a') x) : ∃ a, ∀ y ∈ R, s a y ≤ 0 := by
  classical
  by_contra! hn
  have he (a : A) : ∃ x ∈ R, 0 < s a x ∧ ∀ y ∈ R, s a y ≤ s a x := by
    obtain ⟨z,hz,hp⟩ := hn a
    obtain ⟨x,hx,h⟩ := R.exists_max_image (s a) ⟨z,hz⟩
    exact ⟨x,hx,hp.trans_le (h z hz),h⟩
  choose x hx hp hmax using he
  choose g hg using fun a => step a (x a) (hx a) (hp a) (hmax a)
  let p (a : A) := s a (x a)
  have hmono (a : A) (n : ℕ) : p (g^[n] a) ≤ p a := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans ((hg _).bound _ (hx _)) ih
  have hdrop (a : A) (n : ℕ) (hn : 0 < n) : s (g^[n] a) (x a) < p a := by
    induction n with
    | zero => exact (lt_irrefl _ hn).elim
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases Nat.eq_zero_or_pos n with rfl | hn'
      · exact (hg a).strict
      have hle := hmono a n
      have h := (hg (g^[n] a)).bound _ (hx a)
      apply lt_of_le_of_ne (h.trans hle)
      intro heq
      have he' := (hg (g^[n] a)).equality _ (hx a) (le_antisymm h (hle.trans heq.ge))
      exact (ih hn').ne (he'.trans (le_antisymm hle (heq.ge.trans h)))
  obtain ⟨D,hD,hmem⟩ := finite_drops hΔ s g (fun a => (hg a).change) R.card
  obtain ⟨ε,hε,hgap⟩ := gap hD
  have hb : BddBelow (Set.range p) := ⟨0,by rintro _ ⟨a,rfl⟩; exact (hp a).le⟩
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := exists_lt_of_csInf_lt (Set.range_nonempty p)
    (lt_add_of_pos_right _ hε)
  have hsep (m n : ℕ) (hmn : m < n) (hn : n ≤ R.card)
      (heq : x (g^[m] a) = x (g^[n] a)) : False := by
    let b := g^[m] a
    have he : g^[n-m] b = g^[n] a := by
      rw [show b = g^[m] a from rfl,← Function.iterate_add_apply,Nat.sub_add_cancel hmn.le]
    have hd := hdrop b (n-m) (Nat.sub_pos_of_lt hmn)
    have hm := hmem (n-m) ((Nat.sub_le _ _).trans hn) b _ (hx b)
    change x b = _ at heq
    rw [he,heq] at hd hm
    rw [← heq] at hm
    have hs : ε ≤ p b - p (g^[n] a) := by
      apply hgap _ _ (sub_pos.mpr hd)
      change s b (x b) - s (g^[n] a) (x (g^[n] a)) ∈ D
      rwa [← heq]
    have hba : p b ≤ p a := hmono a m
    linarith [csInf_le hb (Set.mem_range_self (g^[n] a) (f := p))]
  have hc : R.card < (Finset.range (R.card+1)).card := by simp
  obtain ⟨m,hm,n,hn,hmn,heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := fun k => x (g^[k] a)) (fun _ _ => hx _)
  rcases lt_or_gt_of_ne hmn with h|h
  · exact hsep m n h (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) heq
  · exact hsep n m h (Nat.le_of_lt_succ (Finset.mem_range.mp hm)) heq.symm

end Langlands.RealReductive.VoganLieResolution.WeightCone
