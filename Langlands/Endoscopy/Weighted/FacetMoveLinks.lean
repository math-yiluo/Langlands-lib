import Langlands.Endoscopy.Weighted.FacetWildNearby

/-! # Compatible displacements at two positions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Wild

open Nonstandard
universe i x y r

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  {p N : ℕ} {v w z x y : ToralPoint D ℚ} {t : Transport R k}
  {J K : Option R → Option R → Prop}

/-- Vanishing on the blocks with tame shift, including the toral block. -/
def Vanishes (R : Set D.I) (p : ℕ) (v x : ToralPoint D ℚ) : Prop :=
  ∀ a : Option R, ¬ p ∣ (coordShift v a).den → coordShift x a = 0

/-- A relation between the blocks of two positions which pulls back directions. -/
structure Link (p : ℕ) (v w : ToralPoint D ℚ) (J : Option R → Option R → Prop) : Prop where
  row : ∀ a, ∃ b, J a b
  col : ∀ b, ∃ a, J a b
  toral : J none none
  tame : ∀ a b, J a b → ¬ p ∣ (coordShift v a - coordShift w b).den
  pull : ∀ y, Vanishes R p w y → ∃ x, Vanishes R p v x ∧
    ∀ a b, J a b → coordShift x a = coordShift y b

namespace Link

theorem comp (h : Link p v w J) (h' : Link p w z K) (hp : p.Prime) :
    Link p v z (fun a c => ∃ b, J a b ∧ K b c) where
  row a := by
    obtain ⟨b, hb⟩ := h.row a
    obtain ⟨c, hc⟩ := h'.row b
    exact ⟨c, b, hb, hc⟩
  col c := by
    obtain ⟨b, hb⟩ := h'.col c
    obtain ⟨a, ha⟩ := h.col b
    exact ⟨a, b, ha, hb⟩
  toral := ⟨none, h.toral, h'.toral⟩
  tame a c := by
    rintro ⟨b, hb, hc⟩
    simpa only [sub_add_sub_cancel] using primeDen_add hp (h.tame a b hb) (h'.tame b c hc)
  pull u hu := by
    obtain ⟨y, hy, ey⟩ := h'.pull u hu
    obtain ⟨x, hx, ex⟩ := h.pull y hy
    exact ⟨x, hx, fun a c ⟨b, hb, hc⟩ => (ex a b hb).trans (ey b c hc)⟩

theorem index (hp : p.Prime) (hv : t.Position v)
    (hs : ∀ τ a, ¬ p ∣ (t.shift τ a).den) (τ : TameOperator k) :
    Link p v v (fun a b : Option R => Option.map (t.index τ) a = b) where
  row a := ⟨_, rfl⟩
  col := by
    rintro (_ | a)
    · exact ⟨none, rfl⟩
    · exact ⟨some ((t.index τ).symm a), by simp⟩
  toral := rfl
  tame := by
    rintro (_ | a) _ rfl
    · simpa [coordShift] using hp.not_dvd_one
    · simpa [coordShift, ← hv τ a] using hs τ a
  pull y hy := by
    refine ⟨y.comp (t.weight τ).toLinearMap, ?_, ?_⟩
    · rintro (_ | a) ha
      · rfl
      · change y (t.weight τ (D.datum.root a)) = 0
        rw [t.root]
        apply hy (some (t.index τ a))
        simpa [coordShift, ← hv τ a] using primeDen_sub hp ha (hs τ a)
    · rintro (_ | a) _ rfl
      · rfl
      · simp [coordShift, t.root]

/-- Invariance under substitutions implies invariance along all edges of any
relation from the position to itself. -/
theorem loop (h : Link p v v J) (hp : p.Prime) (hx : Invariant R p v x)
    (a b : Option R) (hab : J a b) : coordShift x a = coordShift x b := by
  classical
  have hx0 : Vanishes R p v x := by
    rintro (_ | j) hj
    · rfl
    · exact hx.vanish j hj
  choose g hg using h.row
  let f (j : R) := (g (some j)).getD j
  have hf (u : ToralPoint D ℚ) (hu : Vanishes R p v u) (j : R) :
      u (D.datum.root (f j)) = coordShift u (g (some j)) := by
    unfold f
    cases e : g (some j) with
    | none =>
      apply hu (some j)
      simpa [e, coordShift] using h.tame _ _ (hg (some j))
    | some l => rfl
  have hm (u : ToralPoint D ℚ) (hu : Vanishes R p v u) :
      ∃ u' : ToralPoint D ℚ, Vanishes R p v u' ∧
        (∀ a b, J a b → coordShift u' a = coordShift u b) ∧
        ∀ j : R, u' (D.datum.root j) = u (D.datum.root (f j)) := by
    obtain ⟨u', hu', e⟩ := h.pull u hu
    exact ⟨u', hu', e, fun j => (e _ _ (hg (some j))).trans (hf u hu j).symm⟩
  have hs : Substitution R p v f := by
    constructor
    · intro j
      unfold f
      cases e : g (some j) with
      | none => simpa using hp.not_dvd_one
      | some l => simpa [e, coordShift] using h.tame _ _ (hg (some j))
    · rintro z ⟨⟨u, hu⟩, hz⟩
      have hu' : Vanishes R p v u := by
        rintro (_ | j) hj
        · rfl
        · exact (hu j).trans (hz j hj)
      obtain ⟨u', h0, -, e⟩ := hm u hu'
      exact ⟨⟨u', fun j => (e j).trans (hu _)⟩,
        fun j hj => ((e j).trans (hu _)).symm.trans (h0 (some j) hj)⟩
    · rintro z ⟨⟨u, hu⟩, hz⟩ hfz j
      have hu' : Vanishes R p v u := by
        rintro (_ | l) hl
        · rfl
        · exact (hu l).trans (hz l hl)
      obtain ⟨u', -, he, e⟩ := hm u hu'
      obtain ⟨c, hc⟩ := h.col (some j)
      refine (hu j).symm.trans ((he c _ hc).symm.trans ?_)
      cases c with
      | none => rfl
      | some l => exact (e l).trans ((hu _).trans (hfz l))
  obtain ⟨u, -, he, e⟩ := hm x hx0
  refine Eq.trans ?_ (he _ _ hab)
  cases a with
  | none => rfl
  | some j => exact ((e j).trans (hx.fixed f hs j)).symm

end Link

/-- A pair of displacements works simultaneously for every link between
the positions in either order. -/
theorem aligned (hp : WaldspurgerGood N p) (hr : Module.finrank ℤ D.X ≤ N)
    (h : Link p v w J) (h' : Link p w v K) :
    ∃ x y : ToralPoint D ℚ, (∀ a : R, ¬ p ∣ (v (D.datum.root a) - x (D.datum.root a)).den) ∧
      Invariant R p w y ∧
      (∀ I : Option R → Option R → Prop, Link p v v I →
        ∀ a b, I a b → coordShift x a = coordShift x b) ∧
      (∀ I : Option R → Option R → Prop, Link p v w I →
        ∀ a b, I a b → coordShift x a = coordShift y b) ∧
      (∀ I : Option R → Option R → Prop, Link p w v I →
        ∀ a b, I a b → coordShift y a = coordShift x b) := by
  obtain ⟨y, hy⟩ := exists_invariant R w hp hr
  have hy0 : Vanishes R p w y := by
    rintro (_ | j) hj
    · rfl
    · exact hy.vanish j hj
  obtain ⟨x, -, e⟩ := h.pull y hy0
  have rev (I : Option R → Option R → Prop) (hi : Link p w v I)
      (a b : Option R) (hab : I a b) : coordShift y a = coordShift x b := by
    obtain ⟨c, hc⟩ := h.row b
    exact ((hi.comp h hp.1).loop hp.1 hy a c ⟨b, hab, hc⟩).trans (e b c hc).symm
  have fwd (I : Option R → Option R → Prop) (hi : Link p v w I)
      (a b : Option R) (hab : I a b) : coordShift x a = coordShift y b := by
    obtain ⟨c, hc⟩ := h'.col a
    exact (rev K h' c a hc).symm.trans ((h'.comp hi hp.1).loop hp.1 hy c b ⟨a, hc, hab⟩)
  refine ⟨x, y, ?_, hy, ?_, fwd, rev⟩
  · intro a
    obtain ⟨b, hb⟩ := h.row (some a)
    have ht : ¬ p ∣ (coordShift w b - coordShift y b).den := by
      cases b with
      | none => simpa [coordShift] using hp.1.not_dvd_one
      | some b => exact hy.tame b
    have he := primeDen_add hp.1 (h.tame _ _ hb) ht
    rw [sub_add_sub_cancel, ← e _ _ hb] at he
    exact he
  · intro I hi a b hab
    obtain ⟨c, hc⟩ := h.row b
    exact (fwd _ (hi.comp h hp.1) a c ⟨b, hab, hc⟩).trans (e b c hc).symm

end Langlands.Endoscopy.Weighted.Facet.Wild
