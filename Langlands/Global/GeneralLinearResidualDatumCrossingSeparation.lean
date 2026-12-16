import Langlands.Global.GeneralLinearResidualDatumResidueGrowth

/-! # Separation of the real centres after a singleton crossing -/
noncomputable section
open Filter Langlands.Analysis MeasureTheory Set Submodule NumberField
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Langlands.Global.GeneralLinearResidual
variable {b : ℕ}

namespace HeightIntervalChart
variable {D : HeightIntervalChart b}

/-- No two different centres in the indicated set differ by a half-integer. -/
def SeparatedModHalf (D : HeightIntervalChart b) (x : D.Centre) (A : Set (Fin D.k)) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, ∀ n : ℤ, 2 * (x.val i - x.val j) = n → i = j

theorem separatedModHalf_of_close {x : D.Centre} {A : Set (Fin D.k)}
    (hsep : InjOn x.val A) (hclose : ∀ i ∈ A, ∀ j ∈ A, |x.val i - x.val j| < 1 / 2) :
    D.SeparatedModHalf x A := by
  intro i hi j hj n hn
  have hdist := abs_lt.mp (hclose i hi j hj)
  have hl : (-1 : ℤ) < n := by exact_mod_cast (show (-1 : ℝ) < (n : ℝ) by linarith)
  have hr : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
  rw [show n = 0 by omega, Int.cast_zero] at hn
  exact hsep hi hj (by linarith)

theorem SeparatedModHalf.injective_planeParameter {x : D.Centre} (hx : D.SeparatedModHalf x univ)
    (v : IntervalCentreEuclideanSpace D.m D.d) : Function.Injective (D.planeParameter x v) := by
  intro i j hij
  have he := congrArg Complex.re hij
  apply D.slots.injective
  unfold planeParameter intervalArray at he
  generalize D.slots i = p, D.slots j = q at he ⊢
  obtain ⟨k, t⟩ := p
  obtain ⟨l, u⟩ := q
  simp [intervalExponent] at he
  have hkl : k = l := by
    apply hx k (mem_univ _) l (mem_univ _) ((D.m l : ℤ) - D.m k + 2 * ((t.val : ℤ) - u.val))
    push_cast
    linarith
  subst l
  have htu : t = u := Fin.ext (by exact_mod_cast (show (t.val : ℝ) = u.val by linarith))
  rw [htu]

namespace SingletonMove
variable (M : D.SingletonMove) {h : Fin D.k}
local notation "E" => IntervalCentreEuclideanSpace D.m D.d

/-- At the root each original slot is a half-integer translate of a stationary
interval centre. The moving singleton becomes the slot above the target. -/
theorem exists_stationary_centre (hh : h ∈ D.alignedCrossings M.t M.P) (w : E) (i : Fin b) :
    let ζ := singletonLinePole D.hm M.x M.j M.c h w
    ∃ k, k ≠ M.j ∧ ∃ n : ℤ, D.lineParameter M.x M.u w ζ i =
      intervalCentreLine D.hm M.x M.u w ζ k + (n : ℂ) / 2 := by
  intro ζ
  by_cases hi : (D.slots i).1 = M.j
  · have hn : h ≠ M.j := by rintro rfl; exact M.notMem_crossings hh
    have hs : D.slots i = ⟨M.j, ⟨0, D.hm M.j⟩⟩ := by
      generalize D.slots i = p at hi ⊢
      obtain ⟨k, t⟩ := p
      change k = M.j at hi
      subst k
      have ht : t = ⟨0, D.hm M.j⟩ := by
        apply Fin.ext
        have hj := M.hj
        have := t.isLt
        simp only
        omega
      rw [ht]
    have he := singletonLineFactor_eq_mul_sub D.hm M.x M.u M.hj M.hpos.ne' (M.hdir h hn) w ζ
    rw [show singletonLinePole D.hm M.x M.j M.c h w = ζ from rfl, sub_self, mul_zero] at he
    refine ⟨h, hn, (D.m h : ℤ) + 1, ?_⟩
    simp only [lineParameter, hs, intervalArray, intervalExponent, singletonLineFactor] at he ⊢
    have ht : (D.slots i).2.val = 0 := congrArg (fun p : Σ j, Fin (D.m j) => p.2.val) hs
    rw [ht]
    push_cast at he ⊢
    linear_combination he
  · refine ⟨(D.slots i).1, hi, (D.m (D.slots i).1 : ℤ) - 1 - 2 * (D.slots i).2.val, ?_⟩
    unfold lineParameter intervalArray intervalExponent
    push_cast
    ring

/-- A half-integer difference of real slot values forces equality of the
imaginary parts at the crossing, provided stationary centres are separated. -/
theorem im_eq_of_half_difference (hh : h ∈ D.alignedCrossings M.t M.P)
    (hx : D.SeparatedModHalf M.x {M.j}ᶜ) (v : E) (i j : Fin b) (n : ℤ) :
    let s := D.crossingParameter M.x M.hu M.j h M.c v
    2 * ((s i).re - (s j).re) = n → (s i).im = (s j).im := by
  let w := ((unitLineCoordinates M.u M.hu).symm v).1
  let ζ := singletonLinePole D.hm M.x M.j M.c h w
  obtain ⟨k, hk, a, ha⟩ := M.exists_stationary_centre hh w i
  obtain ⟨l, hl, b', hb⟩ := M.exists_stationary_centre hh w j
  intro s he
  have hdir := (M.hdir k hk).trans (M.hdir l hl).symm
  rw [intervalCentreDifference_apply, intervalCentreDifference_apply, sub_right_inj] at hdir
  change 2 * ((D.lineParameter M.x M.u w ζ i).re - (D.lineParameter M.x M.u w ζ j).re) = n at he
  change (D.lineParameter M.x M.u w ζ i).im = (D.lineParameter M.x M.u w ζ j).im
  rw [ha, hb] at he ⊢
  have hkl : k = l := by
    apply hx k hk l hl (n - a + b')
    simp [intervalCentreLine, hdir] at he
    push_cast
    linarith
  simp [hkl]

/-- Separation descends to every crossing chart, regardless of how the
shorter chart orders its intervals. -/
theorem separatedModHalf_crossing (hh : h ∈ D.alignedCrossings M.t M.P)
    (hx : D.SeparatedModHalf M.x {M.j}ᶜ) {B : HeightIntervalChart b} {x' : B.Centre}
    {hr : D.d M.j = D.d h} (hB : D.IsCrossingChart M.x M.hu hr M.c B x') :
    B.SeparatedModHalf x' univ := by
  obtain ⟨e, he⟩ := hB.2
  obtain ⟨v, hv⟩ := B.ae_separated_centres.exists
  intro k _ l _ n hn
  let top := fun i => B.slots.symm ⟨i, ⟨0, B.hm i⟩⟩
  have hstep := M.im_eq_of_half_difference hh hx (e v) (top k) (top l)
    (n + (B.m k : ℤ) - B.m l)
  dsimp only at hstep
  rw [he v] at hstep
  have him : (B.planeParameter x' v (top k)).im = (B.planeParameter x' v (top l)).im := by
    apply hstep
    simp [top, planeParameter, intervalArray, intervalExponent]
    linarith
  apply hv
  simpa [top, planeParameter, intervalArray] using him

end SingletonMove
end HeightIntervalChart

namespace DatumGramContour
variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    {a : ℕ} {d : Fin b → ℕ} {hd : ∑ i, (d i + 1) = a + 1} {C : DatumGramContour F a d hd}
    {hc : C.HasCorootChart} {D : HeightIntervalChart b} {M : D.SingletonMove}
    {g : Fin C.l → (Fin b → ℂ) → ℂ} {S : ∀ i, CuspidalOperatorRealization F (d i)}
    {L : Fin D.k → PositiveRankCuspidalClass F} {f : (Fin b → ℝ) → ℂ}

/-- A separated singleton move gives separate, absolutely convergent Weyl
integrals on each shorter chart, with the same separation of centres. -/
theorem HasBlockStrip.shift_separated (H : C.HasBlockStrip hc M g)
    (hL : D.HasDatumLabels S L) (hlabel : ∀ p ∈ M.P, L p.1 = L p.2)
    (hx : D.SeparatedModHalf M.x {M.j}ᶜ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    ∃ (B : D.alignedCrossings M.t M.P → HeightIntervalChart b) (x' : ∀ h, (B h).Centre)
      (L' : ∀ h, Fin (B h).k → PositiveRankCuspidalClass F),
      (∀ h, (B h).HasDatumLabels S (L' h) ∧
        (∃ hr : D.d M.j = D.d h, D.IsCrossingChart M.x M.hu hr M.c (B h) (x' h)) ∧
        (B h).SeparatedModHalf (x' h) univ ∧ ∀ i,
          Integrable (C.weightedPlaneKernel i (B h) f (x' h) (C.residueCoefficient M h (B h) (x' h) g i))) ∧
      D.groupedEntry (M.centreAt M.r) (C.blockSum hc f g) =
        D.groupedEntry (M.centreAt M.l) (C.blockSum hc f g) + (2 * Real.pi : ℂ) •
        ∑ h ∈ (D.alignedCrossings M.t M.P).attach,
          (√((D.m M.j : ℝ) * (D.m h : ℝ) / ((D.m M.j : ℝ) + (D.m h : ℝ))) : ℂ) •
            ∑ i, (B h).planeEntry (x' h) (C.weylOrder hc i)
              (C.weightedPlaneKernel i (B h) f (x' h) (C.residueCoefficient M h (B h) (x' h) g i)) := by
  obtain ⟨B, x', L', hB, he⟩ := H.shift hL hlabel hf hs
  have hsep (h : D.alignedCrossings M.t M.P) : (B h).SeparatedModHalf (x' h) univ := by
    obtain ⟨_, hchart⟩ := (hB h).2
    exact M.separatedModHalf_crossing h.property hx hchart
  have hint (h : D.alignedCrossings M.t M.P) (i : Fin C.l) :
      Integrable (C.weightedPlaneKernel i (B h) f (x' h) (C.residueCoefficient M h (B h) (x' h) g i)) := by
    obtain ⟨_, hchart⟩ := (hB h).2
    exact H.integrable_weightedResidue hL hlabel h.property hchart ((hsep h).injective_planeParameter 0)
      ((B h).matchesRanks_of_labels S (hB h).1) hf hs i
  refine ⟨B, x', L', fun h => ⟨(hB h).1, (hB h).2, hsep h, hint h⟩, he.trans ?_⟩
  congr 2
  refine Finset.sum_congr rfl fun h _ => ?_
  congr 1
  exact (B h).groupedPlanePairing_eq_sum Finset.univ (x' h) (C.weylOrder hc) _
    (fun i _ => hint h i) (fun _ _ => Eventually.of_forall fun _ => rfl)

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
