import Langlands.Global.GeneralLinearResidualDatumRegularBlockStrip
import Langlands.Global.GeneralLinearResidualDatumCrossingSeparation

/-! # Subdivision of singleton shifts at isolated crossings -/
noncomputable section
open Filter Langlands.Analysis MeasureTheory Set Submodule NumberField
open scoped Topology
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.Global.GeneralLinearResidual

/-- Add the jumps from arbitrarily small strips bracketing the exceptional
points. The values at the exceptional points themselves are immaterial. -/
theorem eq_add_sum_of_isolated_jumps {ι V : Type*} [AddCommMonoid V]
    (T : ℝ → V) (q : ι → ℝ) (J : ι → V) (A : Finset ι) {l r : ℝ} (hlr : l ≤ r)
    (hin : ∀ i ∈ A, q i ∈ Ioo l r) (hinj : InjOn q A)
    (hreg : ∀ a b, l ≤ a → a ≤ b → b ≤ r → (∀ i ∈ A, q i ∉ Icc a b) → T b = T a)
    (hjump : ∀ i ∈ A, ∀ a b, a < q i → q i < b →
      ∃ s t, s ∈ Ioo a (q i) ∧ t ∈ Ioo (q i) b ∧ T t = T s + J i) :
    T r = T l + ∑ i ∈ A, J i := by
  classical
  induction A using Finset.induction_on_min_value q generalizing l with
  | empty => simpa using hreg l r le_rfl hlr le_rfl (by simp)
  | insert i A hi hmin ih =>
    have hi' := Finset.mem_insert_self i A
    have hsub : A ⊆ insert i A := Finset.subset_insert i A
    have hlt (j) (hj : j ∈ A) : q i < q j :=
      (hmin j hj).lt_of_ne fun e => hi ((hinj hi' (hsub hj) e).symm ▸ hj)
    obtain ⟨b, hb, hbr, hbA⟩ : ∃ b, q i < b ∧ b ≤ r ∧ ∀ j ∈ A, b ≤ q j := by
      rcases A.eq_empty_or_nonempty with h | h
      · exact ⟨r, (hin i hi').2, le_rfl, by simp [h]⟩
      obtain ⟨j, hj, hjmin⟩ := A.exists_min_image q h
      exact ⟨q j, hlt j hj, (hin j (hsub hj)).2.le, hjmin⟩
    obtain ⟨s, t, hs, ht, hst⟩ := hjump i hi' l b (hin i hi').1 hb
    have htr := ht.2.le.trans hbr
    have hls : T s = T l := by
      apply hreg l s le_rfl hs.1.le (hs.2.le.trans (hin i hi').2.le)
      intro j hj hmem
      have hle : q i ≤ q j := by
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact le_rfl
        exact hmin _ hj
      exact hs.2.not_ge (hle.trans hmem.2)
    have hright : T r = T t + ∑ j ∈ A, J j := by
      refine ih htr (fun j hj => ⟨ht.2.trans_le (hbA j hj), (hin j (hsub hj)).2⟩)
        (hinj.mono hsub) ?_ (fun j hj => hjump j (hsub hj))
      intro a d hta had hdr hfree
      apply hreg a d ((hs.1.trans (hs.2.trans ht.1)).le.trans hta) had hdr
      intro j hj hmem
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (ht.1.trans_le hta).not_ge hmem.1
      exact hfree j hj hmem
    rw [hright, hst, hls, Finset.sum_insert hi, add_assoc]

variable {b : ℕ}
namespace HeightIntervalChart
variable {D : HeightIntervalChart b} {x : D.Centre} {j : Fin D.k} {c : ℝ}

/-- The real coordinate of the intersection, independent of transverse height. -/
def crossingTime (D : HeightIntervalChart b) (x : D.Centre) (j : Fin D.k) (c : ℝ) (h : Fin D.k) : ℝ :=
  (singletonLinePole D.hm x j c h 0).re

theorem SeparatedModHalf.injOn_crossingTime {A : Set (Fin D.k)} (hx : D.SeparatedModHalf x A)
    (j : Fin D.k) (hc : c ≠ 0) : InjOn (D.crossingTime x j c) A := by
  intro i hi k hk he
  simp only [crossingTime, singletonLinePole_re, div_left_inj' hc] at he
  apply hx i hi k hk ((D.m k : ℤ) - D.m i)
  push_cast
  linarith

/-- Cut down the walls, keeping the crossing set and its entire local geometry. -/
def SingletonMove.restrict (M : D.SingletonMove) (l r : ℝ) (hlr : l ≤ r)
    (h : ∀ i ∈ D.alignedCrossings M.t M.P, D.crossingTime M.x M.j M.c i ∈ Ioo l r) :
    D.SingletonMove := { M with l, r, hlr, hcross := h }

end HeightIntervalChart
namespace DatumGramContour
variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {a : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)
    {D : HeightIntervalChart b} (g : Fin C.l → (Fin b → ℂ) → ℂ) (L : Fin D.k → PositiveRankCuspidalClass F)
    (x : D.Centre) (u : IntervalCentreEuclideanSpace D.m D.d) (j : Fin D.k) (c : ℝ)
local notation "Y" => (Fin b → ℝ)

/-- The crossing at `h` is covered by a labelled strip with a single pole.
Its clearing factors and walls need only work near this one root. -/
def HasIsolatedBlockCrossing (h : Fin D.k) : Prop :=
  ∃ M : D.SingletonMove, M.x = x ∧ M.u = u ∧ M.j = j ∧ M.c = c ∧
    D.alignedCrossings M.t M.P = {h} ∧ (∀ p ∈ M.P, L p.1 = L p.2) ∧ C.HasBlockStrip hc M g

variable {C hc g L x u j c} {M : D.SingletonMove} {h : Fin D.k} {l r : ℝ}

omit [CompactSpace (AdeleQuotient F)] in
theorem HasBlockStrip.restrict (H : C.HasBlockStrip hc M g) (hl : M.l ≤ l) (hr : r ≤ M.r)
    (hlr : l ≤ r) (hh : ∀ i ∈ D.alignedCrossings M.t M.P, D.crossingTime M.x M.j M.c i ∈ Ioo l r) :
    C.HasBlockStrip hc (M.restrict l r hlr hh) g := by
  obtain ⟨U, hU, ⟨R, A, N, hR, hA, hg⟩, hneg, hclear⟩ := H
  exact ⟨U, hU, ⟨R, A, N, hR, hA, fun w ζ hz => hg w ζ ⟨hl.trans hz.1, hz.2.trans hr⟩⟩,
    hneg, hclear⟩

variable {S : ∀ i, CuspidalOperatorRealization F (d i)} {hu : ‖u‖ = 1} {f : (Fin b → ℝ) → ℂ}

theorem HasIsolatedBlockCrossing.exists_chart (H : C.HasIsolatedBlockCrossing hc g L x u j c h)
    (hL : D.HasDatumLabels S L) (hu : ‖u‖ = 1) (hx : D.SeparatedModHalf x {j}ᶜ) :
    ∃ (B : HeightIntervalChart b) (x' : B.Centre) (L' : Fin B.k → PositiveRankCuspidalClass F),
      B.HasDatumLabels S L' ∧ B.SeparatedModHalf x' univ ∧
        ∃ hr : D.d j = D.d h, D.IsCrossingChart x hu hr c B x' := by
  obtain ⟨M, rfl, rfl, rfl, rfl, hset, hlabel, _⟩ := H
  have hh : h ∈ D.alignedCrossings M.t M.P := by simp [hset]
  have hne : h ≠ M.j := by rintro rfl; exact M.notMem_crossings hh
  have heq : L M.j = L h := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨hp, horder⟩ := Finset.mem_filter.mp hp
    rw [← M.hfirst p hp horder, hlabel p hp]
  obtain ⟨B, x', L', hL', hB⟩ := hL.exists_crossingChart M.x hu M.hj hne.symm heq M.hpos (M.hdir h hne)
  exact ⟨B, x', L', hL', M.separatedModHalf_crossing hh hx hB, hL.rank_eq heq, hB⟩

/-- Within any prescribed neighbourhood of the root there are two walls
whose difference is the residue on the specified shorter chart. -/
theorem HasIsolatedBlockCrossing.jump (H : C.HasIsolatedBlockCrossing hc g L x u j c h)
    (hL : D.HasDatumLabels S L) {B : HeightIntervalChart b} {x' : B.Centre} {hr : D.d j = D.d h}
    (hB : D.IsCrossingChart x hu hr c B x') (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (hl : l < D.crossingTime x j c h) (hr' : D.crossingTime x j c h < r) :
    ∃ s t, s ∈ Ioo l (D.crossingTime x j c h) ∧ t ∈ Ioo (D.crossingTime x j c h) r ∧
      C.blockEntryAt hc g x u f t = C.blockEntryAt hc g x u f s + (2 * Real.pi : ℂ) •
        (√((D.m j : ℝ) * (D.m h : ℝ) / ((D.m j : ℝ) + (D.m h : ℝ))) : ℂ) •
        B.groupedEntry x' (C.blockSum hc f (fun i => D.transverseResidue j h (g i))) := by
  obtain ⟨M, rfl, rfl, rfl, rfl, hset, hlabel, hstrip⟩ := H
  have hh : h ∈ D.alignedCrossings M.t M.P := by simp [hset]
  obtain ⟨s, hs₁, hs₂⟩ := exists_between (max_lt hl (M.hcross _ hh).1)
  obtain ⟨t, ht₁, ht₂⟩ := exists_between (lt_min hr' (M.hcross _ hh).2)
  have hcross : ∀ i ∈ D.alignedCrossings M.t M.P, D.crossingTime M.x M.j M.c i ∈ Ioo s t := by
    simp only [hset, Finset.mem_singleton, forall_eq]
    exact ⟨hs₂, ht₁⟩
  have H' := hstrip.restrict (le_max_right _ _ |>.trans hs₁.le) (ht₂.le.trans (min_le_right _ _))
    (hs₂.trans ht₁).le hcross
  obtain ⟨B', y, L', hB', he⟩ := H'.shift hL hlabel hf hs
  refine ⟨s, t, ⟨(le_max_left _ _).trans_lt hs₁, hs₂⟩, ⟨ht₁, ht₂.trans_le (min_le_left _ _)⟩,
    he.trans ?_⟩
  let i : D.alignedCrossings M.t M.P := ⟨h, hh⟩
  have hi (k : D.alignedCrossings M.t M.P) : k = i :=
    Subtype.ext (Finset.mem_singleton.mp (hset ▸ k.property : (k : Fin D.k) ∈ ({h} : Finset _)))
  erw [Finset.sum_eq_single_of_mem i (Finset.mem_attach _ _) (fun k _ hki => (hki (hi k)).elim)]
  obtain ⟨_, hchart⟩ := (hB' i).2
  have hcomp := (hchart.groupedEntry_eq (C.blockSum hc f
    (fun k => D.transverseResidue M.j h (g k)))).symm.trans (hB.groupedEntry_eq _)
  exact congrArg (fun v : Y → Y → ℂ => C.blockEntryAt hc g M.x M.u f s +
    (2 * Real.pi : ℂ) • (√((D.m M.j : ℝ) * (D.m h : ℝ) / ((D.m M.j : ℝ) + (D.m h : ℝ))) : ℂ) • v) hcomp

/-- Subdivide a move at its real crossings. Away from those times the
analytic data may vary with the point. At each crossing only its own local
strip is used. -/
theorem blockEntryAt_shift_of_isolated (hL : D.HasDatumLabels S L) (hu : ‖u‖ = 1)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (hlr : l ≤ r)
    {A : Finset (Fin D.k)} (hin : ∀ h ∈ A, D.crossingTime x j c h ∈ Ioo l r)
    (hinj : InjOn (D.crossingTime x j c) A)
    (hreg : ∀ a ∈ Icc l r, (∀ h ∈ A, D.crossingTime x j c h ≠ a) →
      ∃ s t, a ∈ Ioo s t ∧ C.HasRegularBlockStrip hc g x u s t)
    (H : ∀ h ∈ A, C.HasIsolatedBlockCrossing hc g L x u j c h)
    {B : A → HeightIntervalChart b} {x' : ∀ h, (B h).Centre}
    (hB : ∀ h : A, ∃ hr : D.d j = D.d h, D.IsCrossingChart x hu hr c (B h) (x' h)) :
    C.blockEntryAt hc g x u f r = C.blockEntryAt hc g x u f l + (2 * Real.pi : ℂ) •
      ∑ h ∈ A.attach, (√((D.m j : ℝ) * (D.m h : ℝ) / ((D.m j : ℝ) + (D.m h : ℝ))) : ℂ) •
        (B h).groupedEntry (x' h) (C.blockSum hc f (fun i => D.transverseResidue j h (g i))) := by
  rw [Finset.smul_sum]
  refine eq_add_sum_of_isolated_jumps _ (fun h : A => D.crossingTime x j c h) _ _ hlr
    (fun h _ => hin h h.property) (fun i _ k _ e => Subtype.ext (hinj i.property k.property e)) ?_ ?_
  · intro s t hls hst htr hfree
    refine blockEntryAt_eq_of_locally_regular (D.matchesRanks_of_labels S hL) hu hf hs hst ?_
    intro a ha
    refine hreg a ⟨hls.trans ha.1, ha.2.trans htr⟩ fun h hh he => ?_
    exact hfree ⟨h, hh⟩ (Finset.mem_attach _ _) (he.symm ▸ ha)
  · intro h _ s t hs' ht'
    obtain ⟨_, hchart⟩ := hB h
    exact (H h h.property).jump hL hchart hf hs hs' ht'

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
