import Langlands.Global.GeneralLinearResidualDatumSlotCancellation
import Langlands.Global.GeneralLinearResidualIntervalDiscBounds

/-! # Aligned contour shift for the continued block sum -/
noncomputable section
open Complex Langlands.Analysis Metric Set Submodule NumberField
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.Global.GeneralLinearResidual.DatumGramContour

variable {F : Type} [Field F] [NumberField F] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} (C : DatumGramContour F a d hd)
    {D : HeightIntervalChart b} {x : D.Centre} {u : IntervalCentreEuclideanSpace D.m D.d}
    {l r : ℝ} {t : Fin D.k → ℤ} {P : Finset (Fin D.k × Fin D.k)}
    {U : Set (Fin b → ℂ)} {g : Fin C.l → (Fin b → ℂ) → ℂ}
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)

/-- Polynomial growth of the coefficients after clearing the coordinate
poles, on a uniform family of auxiliary discs along the strip. -/
def HasClearedDiscGrowth (g : Fin C.l → Z → ℂ) (x : D.Centre)
    (u : IntervalCentreEuclideanSpace D.m D.d) (l r : ℝ) (t : Fin D.k → ℤ)
    (P : Finset (Fin D.k × Fin D.k)) (U : Set Z) : Prop :=
  ∃ (R B : ℝ) (N : ℕ), 0 < R ∧ 0 ≤ B ∧
    ∀ (w : (ℝ ∙ u)ᗮ) (ζ : ℂ), ζ.re ∈ Icc l r →
      ∀ z ∈ closedBall (0 : ℂ) ((D.alignedPairs t P 1).card * R),
      let s := D.perturbedLine x u w ζ z
      s ∈ U ∧ (D.alignedDenominator t P s ≠ 0 → ∀ i,
        ‖D.alignedDenominator t P s * g i s‖ ≤ B * (1 + ‖s‖) ^ N)

variable {C}

theorem HasClearedDiscGrowth.stripBounds (hg : C.HasClearedDiscGrowth g x u l r t P U)
    (hc : C.HasCorootChart) (hu : ‖u‖ = 1) (f : Y → ℂ) (y y' : Y) :
    C.HasAlignedStripBounds f x hu l r t P U (C.weylSlots hc) (C.slotTerm hc f g y y') := by
  obtain ⟨R, B, N, hR, hB, hg⟩ := hg
  let ρ : ℝ := (D.alignedPairs t P 1).card * R
  obtain ⟨A, hA, ha⟩ := D.perturbedLine_strip_bound x hu l r ρ
  obtain ⟨M, hM, hm⟩ := D.weylHeightTest_disc_bound x u l r ρ y y'
  obtain ⟨K, hK, hk⟩ := D.alignedPoleProduct_bound t P
  refine ⟨C.indexOfSlot hc, R, K * B * M * A ^ (P.card + N), P.card + N, hR,
    by positivity, fun w ζ hζ z hz => ?_⟩
  let s := D.perturbedLine x u w ζ z
  obtain ⟨hs, hb⟩ := hg w ζ hζ z hz
  refine ⟨hs, fun hn => ⟨fun j => D.alignedPoleProduct t P s *
    (D.alignedDenominator t P s * g (C.indexOfSlot hc j) s) * weylHeightTest j⁻¹ y y' s,
    fun j _ => ⟨?_, ?_⟩⟩⟩
  · let v := unitLineCoordinates u hu (w, ζ.im)
    have he : 1 + ‖s‖ ≤ A * (1 + ‖v‖) := ha w ζ hζ z hz
    rw [norm_mul, norm_mul]
    calc
      _ ≤ (K * (1 + ‖s‖) ^ P.card) * (B * (1 + ‖s‖) ^ N) * M :=
        mul_le_mul (mul_le_mul (hk s) (hb hn _) (norm_nonneg _) (by positivity))
          (hm w ζ hζ z hz _) (norm_nonneg _) (by positivity)
      _ = K * B * M * (1 + ‖s‖) ^ (P.card + N) := by rw [pow_add]; ring
      _ ≤ K * B * M * (A * (1 + ‖v‖)) ^ (P.card + N) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he _) (by positivity)
      _ = _ := by rw [mul_pow, ← mul_assoc]
  · change D.alignedDenominator t P s * D.alignedPoleProduct t P s *
      C.slotTerm hc f g y y' j s = C.laplaceWeight f (C.indexOfSlot hc j) s * _
    unfold slotTerm slotWeight
    ring

variable [CompactSpace (AdeleQuotient F)] {S : ∀ i, CuspidalOperatorRealization F (d i)}
    {L : Fin D.k → PositiveRankCuspidalClass F} {f : (Fin b → ℝ) → ℂ}

/-- Contour shift for the full block sum, with coefficient estimates separate
from the profile and translation weights. -/
theorem blockSum_shift (hc : C.HasCorootChart) (hL : D.HasDatumLabels S L)
    (hg : C.HasClearedDiscGrowth g x u l r t P U) (hu : ‖u‖ = 1)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (hU : IsOpen U)
    (hor : ∀ p ∈ P, p.swap ∉ P) (hlabel : ∀ p ∈ P, L p.1 = L p.2)
    (hneg : ∀ p ∈ D.alignedPairs t P 0, ∀ s ∈ U, s p.1 = s p.2 →
      D.alignedDenominator t P s ≠ 0 → ∀ w ∈ C.weylSlots hc,
      g (C.indexOfSlot hc (w * Equiv.swap p.1 p.2)) s = -g (C.indexOfSlot hc w) s)
    (hclear : ∀ y z, ∃ H : Z → ℂ, DifferentiableOn ℂ H U ∧ ∀ s ∈ U,
      D.alignedDenominator t P s ≠ 0 →
      H s = D.alignedDenominator t P s * C.blockSum hc f g y z s)
    {j : Fin D.k} (hj : D.m j = 1) (hfirst : ∀ p ∈ P, D.alignedPoleOrder t p ≠ 0 → p.1 = j)
    {c : ℝ} (hpos : 0 < c) (hdir : ∀ h ≠ j, intervalCentreDifference D.hm j h u = c)
    (hsep : Set.InjOn x.val (D.alignedCrossings t P))
    (hclose : ∀ i ∈ D.alignedCrossings t P, ∀ h ∈ D.alignedCrossings t P, |x.val i - x.val h| < 1 / 2)
    (hlr : l ≤ r)
    (hcross : ∀ h ∈ D.alignedCrossings t P, l < (singletonLinePole D.hm x j c h 0).re ∧
      (singletonLinePole D.hm x j c h 0).re < r) :
    let T := C.blockSum hc f g
    let e := intervalCentreEuclideanEquiv D.m D.d D.hm
    ∃ (B : D.alignedCrossings t P → HeightIntervalChart b) (x' : ∀ h, (B h).Centre)
      (L' : ∀ h, Fin (B h).k → PositiveRankCuspidalClass F),
      (∀ h, (B h).HasDatumLabels S (L' h) ∧ ∃ hr : D.d j = D.d h,
        D.IsCrossingChart x hu hr c (B h) (x' h)) ∧
      D.groupedEntry (x + r • e.symm u) T = D.groupedEntry (x + l • e.symm u) T + (2 * Real.pi : ℂ) •
        ∑ h ∈ (D.alignedCrossings t P).attach,
          (√((D.m j : ℝ) * (D.m h : ℝ) / ((D.m j : ℝ) + (D.m h : ℝ))) : ℂ) •
            (B h).groupedEntry (x' h) (fun y z => D.transverseResidue j h (T y z)) := by
  have hp : ∀ p ∈ P, p.1 ≠ p.2 := by
    rintro ⟨i,k⟩ hik (he : i = k)
    subst k
    exact hor _ hik hik
  have heq (h : D.alignedCrossings t P) : L j = L h := by
    obtain ⟨p, hmem, he⟩ := Finset.mem_image.mp h.property
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hmem
    rw [← hfirst p h₁ h₂, ← he]
    exact hlabel p h₁
  have hcancel := fun y z => C.slotTerm_aligned_cancellation hc f g y z
    (D.matchesRanks_of_labels S hL) t P hor (fun p hp => hL.rank_eq (hlabel p hp))
    (U := U) hneg (hclear y z)
  obtain ⟨B, x', L', hjc, hshift⟩ := groupedEntry_shift hL (C.slotTerm hc f g)
    (hg.stripBounds hc hu f) hf hs hp hU hcancel hj hfirst hpos hdir hsep hclose hlr heq hcross
  refine ⟨B, x', L', fun h => ⟨(hjc h).1, hL.rank_eq (heq h), (hjc h).2⟩, ?_⟩
  have hsum : C.blockSum hc f g = fun y z s => ∑ i ∈ C.weylSlots hc, C.slotTerm hc f g y z i s :=
    funext fun y => funext fun z => funext fun s => C.blockSum_eq_sum_slotTerm hc f g y z s
  rw [hsum]
  exact hshift

end Langlands.Global.GeneralLinearResidual.DatumGramContour
