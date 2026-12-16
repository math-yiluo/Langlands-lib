import Langlands.Global.GeneralLinearResidualDatumAdmissibleCentres

/-! # The half-step from an admissible base to a singleton residue plane -/
noncomputable section
open Langlands.Analysis Set Submodule NumberField
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Langlands.Global.GeneralLinearResidual.HeightIntervalChart

variable {b : ℕ} (D : HeightIntervalChart b)

/-- Raise one real centre relative to the rest, with the common translation
chosen to keep the weighted sum zero. -/
def raiseCentre (x : D.Centre) (i : Fin D.k) (s : ℝ) : D.Centre :=
  x + s • intervalCentreDirection D.m D.d i D.centreWeight_pos.ne'

theorem raiseCentre_sub (x : D.Centre) (i : Fin D.k) (s : ℝ) (a l : Fin D.k) :
    (D.raiseCentre x i s).val a - (D.raiseCentre x i s).val l =
      x.val a - x.val l + ((if a = i then s else 0) - (if l = i then s else 0)) := by
  let v := intervalCentreDirection D.m D.d i D.centreWeight_pos.ne'
  change x.val a + s * v.val a - (x.val l + s * v.val l) = _
  rw [add_sub_add_comm, ← mul_sub, intervalCentreDirection_difference, mul_sub]
  simp [mul_ite]

theorem centre_ext {x y : D.Centre}
    (hdiff : ∀ a l, x.val a - x.val l = y.val a - y.val l) : x = y := by
  have hx : ∑ i, ((D.m i * D.d i : ℕ) : ℝ) * x.val i = 0 := by
    rw [← intervalCentreForm_apply, ← LinearMap.mem_ker]
    exact x.property
  have hy : ∑ i, ((D.m i * D.d i : ℕ) : ℝ) * y.val i = 0 := by
    rw [← intervalCentreForm_apply, ← LinearMap.mem_ker]
    exact y.property
  apply Subtype.ext
  funext a
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp ?_).resolve_left D.centreWeight_pos.ne'
  rw [Finset.sum_mul]
  calc
    _ = ∑ i, ((D.m i * D.d i : ℕ) : ℝ) * (x.val i - y.val i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show x.val a - y.val a = x.val i - y.val i by linarith [hdiff a i]]
    _ = 0 := by simp only [mul_sub, Finset.sum_sub_distrib, hx, hy, sub_self]

variable {D} {x : D.Centre} {t : ℕ} {R η : ℝ}

theorem SeparatedModHalf.raiseCentre_half (hx : D.SeparatedModHalf x univ) (i : Fin D.k) :
    D.SeparatedModHalf (D.raiseCentre x i (1 / 2)) univ := by
  intro a ha l hl n hn
  rw [raiseCentre_sub] at hn
  apply hx a ha l hl (n - ((if a = i then 1 else 0) - (if l = i then 1 else 0)))
  split_ifs at hn ⊢ <;> push_cast <;> linarith

/-- On the whole half-step the gaps can shrink and the tail spread can grow
by at most half a unit. -/
theorem IsAdmissibleCentre.raiseCentre (hx : D.IsAdmissibleCentre x t R η)
    (i : Fin D.k) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
    D.IsAdmissibleCentre (D.raiseCentre x i s) t (R - 1 / 2) (η + 1 / 2) := by
  constructor
  · intro a l hal ha
    rw [raiseCentre_sub]
    split_ifs <;> linarith [hs.1, hs.2, hx.1 a l hal ha]
  · intro a l ha hl
    have hg := abs_lt.mp (hx.2 a l ha hl)
    rw [raiseCentre_sub, abs_lt]
    split_ifs <;> constructor <;> linarith [hs.1, hs.2]

/-- The positions before and after deleting `j` agree up to the index shift.
The centre differences on the shorter chart are taken before the half-step. -/
def IsJoinBase (D : HeightIntervalChart b) (x : D.Centre) (j h : Fin D.k)
    (B : HeightIntervalChart b) (y : B.Centre) (i : Fin B.k) (σ : Fin B.k → Fin D.k) : Prop :=
  StrictMono σ ∧ (∀ a, (σ a).val = if a.val < j.val then a.val else a.val + 1) ∧
    σ i = h ∧ (∀ a, B.m a = (if a = i then 1 else 0) + D.m (σ a)) ∧
    (∀ a l, y.val a - y.val l = x.val (σ a) - x.val (σ l))

variable {j h : Fin D.k} {B : HeightIntervalChart b} {y : B.Centre} {i : Fin B.k}
    {σ : Fin B.k → Fin D.k}

theorem IsJoinBase.admissible (H : D.IsJoinBase x j h B y i σ)
    (hx : D.IsAdmissibleCentre x j.val R η) : B.IsAdmissibleCentre y j.val R η := by
  constructor
  · intro a l hal ha
    rw [H.2.2.2.2]
    exact hx.1 _ _ (H.1 hal) (by rw [H.2.1 a, ite_eq_left ha]; exact ha)
  · intro a l ha hl
    rw [H.2.2.2.2]
    apply hx.2
    · rw [H.2.1 a, ite_eq_right (not_lt.mpr ha)]; omega
    · rw [H.2.1 l, ite_eq_right (not_lt.mpr hl)]; omega

theorem IsJoinBase.separated (H : D.IsJoinBase x j h B y i σ) (hx : D.SeparatedModHalf x univ) :
    B.SeparatedModHalf y univ := by
  intro a _ l _ n hn
  rw [H.2.2.2.2] at hn
  exact H.1.injective (hx _ (mem_univ _) _ (mem_univ _) n hn)

theorem IsJoinBase.tail (H : D.IsJoinBase x j h B y i σ) (hjh : j < h) : j.val ≤ i.val := by
  have hh := H.2.1 i
  rw [H.2.2.1] at hh
  split at hh <;> omega

theorem IsJoinBase.singleton_prefix (H : D.IsJoinBase x j h B y i σ) (hjh : j < h)
    (hm : ∀ a : Fin D.k, a < j → D.m a = 1) (a : Fin B.k) (ha : a.val < j.val) : B.m a = 1 := by
  have hσ : σ a < j := by
    change (σ a).val < j.val
    rw [H.2.1, ite_eq_left ha]
    exact ha
  rw [H.2.2.2.1, ite_eq_right (show a ≠ i by have := H.tail hjh; omega), zero_add, hm _ hσ]

private theorem joined_half_step {n : ℕ} {m d : Fin (n + 1) → ℕ}
    (hm : ∀ a, 0 < m a) (hd : ∀ a, 0 < d a) (slots : Fin b ≃ (Σ a, Fin (m a)))
    (x : IntervalCentreSpace m d) {u : IntervalCentreEuclideanSpace m d}
    (j : Fin (n + 1)) (i : Fin n) (hj : m j = 1) (hrank : d j = d (j.succAbove i))
    (hc : 0 < intervalCentreDifference hm j (j.succAbove i) u)
    (hdir : ∀ a, a ≠ j → intervalCentreDifference hm j a u =
      intervalCentreDifference hm j (j.succAbove i) u) :
    let B := joinedHeightIntervalChart hm hd slots j i
    let y := B.centreOfHeights (fun a => x.val (j.succAbove a))
    let x₀ := singletonCrossingBase hm x j (j.succAbove i) u
    B.raiseCentre y i (1 / 2) =
      intervalCentreJoinBase hm j i hrank x₀ (singletonCrossingBase_difference hm x hj hc) := by
  intro B y x₀
  let e := intervalCentreEuclideanEquiv m d hm
  let z := (singletonLinePole hm x j (intervalCentreDifference hm j (j.succAbove i) u)
    (j.succAbove i) 0).re
  have hstat (a l : Fin n) : x₀.val (j.succAbove a) - x₀.val (j.succAbove l) =
      x.val (j.succAbove a) - x.val (j.succAbove l) := by
    have he := (hdir _ (j.succAbove_ne a)).trans (hdir _ (j.succAbove_ne l)).symm
    have hv : (e.symm u).val (j.succAbove a) = (e.symm u).val (j.succAbove l) :=
      sub_right_inj.mp he
    change x.val (j.succAbove a) + z * (e.symm u).val (j.succAbove a) -
      (x.val (j.succAbove l) + z * (e.symm u).val (j.succAbove l)) = _
    rw [hv, add_sub_add_right_eq_sub]
  have happ (a : Fin n) :
      (intervalCentreJoinBase hm j i hrank x₀ (singletonCrossingBase_difference hm x hj hc)).val a =
        x₀.val (j.succAbove a) + (if a = i then 1 / 2 else 0) := by
    change (if a = i then x₀.val (j.succAbove i) + (m j : ℝ) / 2 else x₀.val (j.succAbove a)) = _
    split_ifs with ha
    · rw [ha, hj, Nat.cast_one]
    · rw [add_zero]
  apply B.centre_ext
  intro a l
  erw [B.raiseCentre_sub y i _ a l, happ a, happ l, add_sub_add_comm (x₀.val _), hstat, B.centreOfHeights_sub]
  rfl

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {d : Fin b → ℕ}
    {S : ∀ a, CuspidalOperatorRealization F (d a)} {L : Fin D.k → PositiveRankCuspidalClass F}

/-- The shorter chart with inherited order, labels and a base before the half-step.
Raising just the lengthened interval by half a unit gives the crossing plane. -/
theorem HasDatumLabels.exists_joinBase (hL : D.HasDatumLabels S L)
    (x : D.Centre) {u : IntervalCentreEuclideanSpace D.m D.d} (hu : ‖u‖ = 1)
    (hj : D.m j = 1) (hne : j ≠ h) (heq : L j = L h) {c : ℝ} (hc : 0 < c)
    (hdir : ∀ a, a ≠ j → intervalCentreDifference D.hm j a u = c) :
    ∃ (B : HeightIntervalChart b) (y : B.Centre) (i : Fin B.k) (σ : Fin B.k → Fin D.k),
      B.HasDatumLabels S (L ∘ σ) ∧ D.IsJoinBase x j h B y i σ ∧
      D.IsCrossingChart x hu (hL.rank_eq heq) c B (B.raiseCentre y i (1 / 2)) := by
  have hrank := hL.rank_eq heq
  obtain ⟨k, hk, m, r, hm, hd, slots⟩ := D
  cases k with
  | zero => exact (Nat.lt_irrefl _ hk).elim
  | succ n =>
    change Fin (n + 1) at j h
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne.symm
    have hi := hdir _ (j.succAbove_ne i)
    subst c
    let B := joinedHeightIntervalChart hm hd slots j i
    let y := B.centreOfHeights (fun a => x.val (j.succAbove a))
    refine ⟨B, y, i, j.succAbove, joined_labels S hm hd slots j i hL heq,
      ⟨Fin.strictMono_succAbove j, ?_, rfl, ?_, B.centreOfHeights_sub _⟩, ?_⟩
    · intro a
      change Fin n at a
      change (j.succAbove a).val = if a.val < j.val then a.val else a.val + 1
      split_ifs with ha
      · rw [Fin.succAbove_of_castSucc_lt _ _ ha, Fin.val_castSucc]
      · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt ha), Fin.val_succ]
    · intro a
      change intervalJoinLengths m j i a = _
      simp only [intervalJoinLengths, show m j = 1 from hj]
      rfl
    · let e := intervalCentreJoinIsometry hm j i hrank
      refine ⟨rfl, e, fun v => ?_⟩
      have hb := joined_half_step hm hd slots x j i hj hrank hc hdir
      dsimp only at hb
      rw [hb]
      funext a
      let w := ((unitLineCoordinates u hu).symm (e v).val).1
      have ha := intervalCentreLine_singletonPole_join hm x hj i hrank hc w
      dsimp only at ha
      have hw : singletonCrossingProjection hm (j.ne_succAbove i) hrank hc w = e v :=
        singletonCrossingProjection_unitLine hm x (j.ne_succAbove i) hrank hu hc (e v)
      rw [hw, show (intervalCentreJoinIsometry hm j i hrank).symm (e v) = v from
        e.symm_apply_apply v] at ha
      exact intervalJoinSlotEquiv_array m j i _ _ ha.1 ha.2 (slots a)

end Langlands.Global.GeneralLinearResidual.HeightIntervalChart
