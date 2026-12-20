import Langlands.Global.GeneralLinearResidualDatumDominantResidue

/-! # Real slots after joining the two extreme positions -/
noncomputable section
open Set
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Langlands.Global.GeneralLinearResidual
variable {b : ℕ} {j h : Fin b}

/-- The closed ordered chamber with all gaps except the indicated one
strictly below one. -/
def InDominantResidueRegion (j h : Fin b) (z : Fin b → ℝ) : Prop :=
  Antitone z ∧ ∀ a l, (a,l) ≠ (j,h) → z a - z l < 1

theorem inDominantResidueRegion_of_extremes {z : Fin b → ℝ} (hz : StrictAnti z)
    (hj : ∀ a, j ≤ a) (hh : ∀ a, a ≤ h) (he : z j - z h = 1) :
    InDominantResidueRegion j h z := by
  refine ⟨hz.antitone, fun a l hne => ?_⟩
  rcases (hj a).eq_or_lt with rfl | ha
  · have hl := lt_of_le_of_ne (hh l) (fun e => hne (by rw [e]))
    linarith [hz hl]
  · linarith [hz ha, hz.antitone (hh l)]

namespace HeightIntervalChart
variable (B : HeightIntervalChart b)

/-- Real coordinates of the interval plane in the original block order. -/
def realSlots (y : B.Centre) (a : Fin b) : ℝ :=
  B.realTop y (B.slots a).1 - (B.slots a).2.val

theorem planeParameter_re_realSlots (y : B.Centre)
    (v : IntervalCentreEuclideanSpace B.m B.d) (a : Fin b) :
    (B.planeParameter y v a).re = B.realSlots y a := planeParameter_re_top v a

theorem realSlots_mem_segment {x y z : B.Centre} (hz : z ∈ segment ℝ x y) :
    B.realSlots z ∈ segment ℝ (B.realSlots x) (B.realSlots y) := by
  obtain ⟨p, q, hp, hq, he, rfl⟩ := hz
  refine ⟨p, q, hp, hq, he, ?_⟩
  funext a
  simp only [Pi.add_apply, Pi.smul_apply, realSlots, realTop, Submodule.coe_add,
    Submodule.coe_smul_of_tower, smul_eq_mul]
  rw [show p = 1 - q by linarith]
  ring

variable {B} {i : Fin B.k} {y : B.Centre}

/-- In an ordered plane of width one, the unique double interval
occupies the extreme slots. Its offsets survive centring. -/
theorem realSlots_zero_of_double (hm : B.m i = 2) (hs : ∀ l, l ≠ i → B.m l = 1)
    (ho : StrictAnti (B.realSlots y)) (hj : ∀ a, j ≤ a) (hh : ∀ a, a ≤ h)
    (he : B.realSlots y j - B.realSlots y h = 1) :
    ∀ a, B.realSlots 0 a = if a = j then 1 / 2 else if a = h then -(1 / 2) else 0 := by
  let t : Fin (B.m i) := ⟨0, by omega⟩
  let u : Fin (B.m i) := ⟨1, by omega⟩
  let l := B.slots.symm ⟨i,t⟩
  let k := B.slots.symm ⟨i,u⟩
  have hl : B.slots l = ⟨i,t⟩ := B.slots.apply_symm_apply _
  have hk : B.slots k = ⟨i,u⟩ := B.slots.apply_symm_apply _
  have hlt : (B.slots l).2.val = 0 := congrArg (fun p : Σ a, Fin (B.m a) => p.2.val) hl
  have hku : (B.slots k).2.val = 1 := congrArg (fun p : Σ a, Fin (B.m a) => p.2.val) hk
  have hgap : B.realSlots y l - B.realSlots y k = 1 := by
    simp [realSlots, hlt, hku, hl, hk]
  have hlj : l = j := ho.injective (by linarith [ho.antitone (hj l), ho.antitone (hh k)])
  have hkh : k = h := ho.injective (by linarith [ho.antitone (hj l), ho.antitone (hh k)])
  intro a
  split_ifs with ha ha'
  · rw [ha, ← hlj]
    norm_num [realSlots, hlt, hl, realTop, hm]
  · rw [ha', ← hkh]
    norm_num [realSlots, hku, hk, realTop, hm]
  · have hne : (B.slots a).1 ≠ i := by
      intro hi
      obtain ⟨⟨m,n⟩, hmn⟩ := B.slots.symm.surjective a
      change B.slots.symm ⟨m,n⟩ = a at hmn
      rw [← hmn, Equiv.apply_symm_apply] at hi
      change m = i at hi
      subst m
      have hnu : n = t ∨ n = u := by
        have hn := n.isLt
        rcases (show n.val = 0 ∨ n.val = 1 by omega) with hn'|hn'
        · exact .inl (Fin.ext hn')
        · exact .inr (Fin.ext hn')
      rcases hnu with rfl | rfl
      · exact ha (hmn.symm.trans hlj)
      · exact ha' (hmn.symm.trans hkh)
    have hm' := hs _ hne
    have ht : (B.slots a).2.val = 0 := by have := (B.slots a).2.isLt; omega
    norm_num [realSlots, realTop, hm', ht]

theorem dominantRegion_zero_of_double (hm : B.m i = 2) (hs : ∀ l, l ≠ i → B.m l = 1)
    (ho : StrictAnti (B.realSlots y)) (hj : ∀ a, j ≤ a) (hh : ∀ a, a ≤ h)
    (he : B.realSlots y j - B.realSlots y h = 1) :
    InDominantResidueRegion j h (B.realSlots 0) := by
  have hr := realSlots_zero_of_double hm hs ho hj hh he
  constructor
  · intro a l hal
    have hj' : l = j → a = j := fun e => le_antisymm (hal.trans_eq e) (hj a)
    have hh' : a = h → l = h := fun e => le_antisymm (hh l) (e ▸ hal)
    rw [hr, hr]
    split_ifs <;> norm_num1
    all_goals tauto
  · intro a l hne
    rw [hr, hr]
    split_ifs <;> norm_num
    exact hne (Prod.ext (by assumption) (by assumption))

end HeightIntervalChart

/-- The same positive lower bound works simultaneously on all vertical
planes over the segment. -/
theorem InDominantResidueRegion.segment_bounds {x y : Fin b → ℝ}
    (hx : InDominantResidueRegion j h x) (hy : InDominantResidueRegion j h y)
    {α : Type*} (L : Fin b → α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : Fin b → ℂ, (fun a => (s a).re) ∈ segment ℝ x y →
      Antitone (fun a => (s a).re) ∧ (∀ a, |(s a).re| ≤ ‖x‖ + ‖y‖) ∧
        δ ≤ ‖dominantCofactor L j h s‖ := by
  let J := (dominantPairs L).erase (j,h)
  let D := fun p : Fin b × Fin b => min (1 - (x p.1 - x p.2)) (1 - (y p.1 - y p.2))
  refine ⟨∏ p ∈ J, D p, Finset.prod_pos ?_, ?_⟩
  · rintro ⟨i,k⟩ hp
    have hn := (Finset.mem_erase.mp hp).1
    exact lt_min (sub_pos.mpr (hx.2 _ _ hn)) (sub_pos.mpr (hy.2 _ _ hn))
  rintro s ⟨u, v, hu, hv, he, h⟩
  have hr (a) : (s a).re = u * x a + v * y a := congrFun h.symm a
  refine ⟨fun a l hal => ?_, fun a => ?_, ?_⟩
  · dsimp only
    rw [hr, hr]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx.1 hal) hu)
      (mul_le_mul_of_nonneg_left (hy.1 hal) hv)
  · rw [hr]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hu]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (norm_le_pi_norm x a)
    · rw [abs_mul, abs_of_nonneg hv]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (norm_le_pi_norm y a)
  rw [dominantCofactor, coordinateDifferenceProduct, Complex.norm_prod]
  apply Finset.prod_le_prod₀
  · rintro ⟨i,k⟩ hp
    have hn := (Finset.mem_erase.mp hp).1
    exact (lt_min (sub_pos.mpr (hx.2 _ _ hn)) (sub_pos.mpr (hy.2 _ _ hn))).le
  intro p _
  apply le_trans _ (Complex.abs_re_le_norm _)
  rw [Complex.sub_re, Complex.one_re, Complex.sub_re, hr, hr]
  apply le_abs.mpr
  right
  have h₁ : D p ≤ 1 - (x p.1 - x p.2) := min_le_left _ _
  have h₂ : D p ≤ 1 - (y p.1 - y p.2) := min_le_right _ _
  linarith [mul_le_mul_of_nonneg_left h₁ hu, mul_le_mul_of_nonneg_left h₂ hv,
    congrArg (· * D p) he]

end Langlands.Global.GeneralLinearResidual
