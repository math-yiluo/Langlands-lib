import Langlands.Global.GeneralLinearResidualDatumResidueProfile

/-! # Shifting a singleton and retaining the block sum on each crossing plane -/
noncomputable section
open Filter Langlands.Analysis MeasureTheory Set Submodule NumberField
open scoped Topology
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace Langlands.Global.GeneralLinearResidual
variable {b : ℕ}
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)

namespace HeightIntervalChart
/-- A strip in the direction moving a singleton relative to the other
intervals, with oriented pairs and separated interior crossings. -/
structure SingletonMove (D : HeightIntervalChart b) where
  x : D.Centre
  u : IntervalCentreEuclideanSpace D.m D.d
  hu : ‖u‖ = 1
  l : ℝ
  r : ℝ
  hlr : l ≤ r
  t : Fin D.k → ℤ
  P : Finset (Fin D.k × Fin D.k)
  hor : ∀ p ∈ P, p.swap ∉ P
  j : Fin D.k
  hj : D.m j = 1
  hfirst : ∀ p ∈ P, D.alignedPoleOrder t p ≠ 0 → p.1 = j
  c : ℝ
  hpos : 0 < c
  hdir : ∀ h ≠ j, intervalCentreDifference D.hm j h u = c
  hsep : Set.InjOn x.val (D.alignedCrossings t P)
  hclose : ∀ i ∈ D.alignedCrossings t P, ∀ h ∈ D.alignedCrossings t P, |x.val i - x.val h| < 1 / 2
  hcross : ∀ h ∈ D.alignedCrossings t P, l < (singletonLinePole D.hm x j c h 0).re ∧
    (singletonLinePole D.hm x j c h 0).re < r

namespace SingletonMove
variable {D : HeightIntervalChart b} (M : D.SingletonMove)

/-- Real centre at coordinate `a` along the strip. -/
def centreAt (a : ℝ) : D.Centre :=
  M.x + a • (intervalCentreEuclideanEquiv D.m D.d D.hm).symm M.u

theorem offDiagonal : ∀ p ∈ M.P, p.1 ≠ p.2 := by
  rintro ⟨i,k⟩ hik (he : i = k)
  subst k
  exact M.hor _ hik hik

theorem notMem_crossings : M.j ∉ D.alignedCrossings M.t M.P :=
  D.notMem_alignedCrossings M.t M.P M.offDiagonal M.hfirst

end SingletonMove
end HeightIntervalChart

namespace DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} (C : DatumGramContour F a d hd)
    (hc : C.HasCorootChart) {D : HeightIntervalChart b} (M : D.SingletonMove)
    (g : Fin C.l → (Fin b → ℂ) → ℂ)

/-- Strip estimates, sign reversal and holomorphy after clearing all
translated sums for smooth compactly supported profiles. -/
def HasBlockStrip : Prop :=
  ∃ U : Set Z, IsOpen U ∧ C.HasClearedDiscGrowth g M.x M.u M.l M.r M.t M.P U ∧
    (∀ p ∈ D.alignedPairs M.t M.P 0, ∀ s ∈ U, s p.1 = s p.2 →
      D.alignedDenominator M.t M.P s ≠ 0 → ∀ w ∈ C.weylSlots hc,
      g (C.indexOfSlot hc (w * Equiv.swap p.1 p.2)) s = -g (C.indexOfSlot hc w) s) ∧
    ∀ f : Y → ℂ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∀ y z, ∃ H : Z → ℂ, DifferentiableOn ℂ H U ∧ ∀ s ∈ U,
        D.alignedDenominator M.t M.P s ≠ 0 →
        H s = D.alignedDenominator M.t M.P s * C.blockSum hc f g y z s

variable {C hc M g} [CompactSpace (AdeleQuotient F)]
    {S : ∀ i, CuspidalOperatorRealization F (d i)} {L : Fin D.k → PositiveRankCuspidalClass F}

/-- Recover the one-gap limits on the entire crossing chart by evaluating the
regular numerator at the root and dividing by the other gaps. -/
theorem HasBlockStrip.profileGapLimits (H : C.HasBlockStrip hc M g) (hL : D.HasDatumLabels S L)
    (hlabel : ∀ p ∈ M.P, L p.1 = L p.2) {h : Fin D.k} (hh : h ∈ D.alignedCrossings M.t M.P)
    {B : HeightIntervalChart b} {x' : B.Centre} {hr : D.d M.j = D.d h}
    (hB : D.IsCrossingChart M.x M.hu hr M.c B x') (v : IntervalCentreEuclideanSpace B.m B.d) :
    C.HasProfileGapLimits hc D M.j h g (B.planeParameter x' v) := by
  obtain ⟨U, hU, hg, hneg, hclear⟩ := H
  obtain ⟨e, he⟩ := hB.2
  rw [← he v]
  intro f hf hs y
  have hD := D.matchesRanks_of_labels S hL
  have hcancel := C.slotTerm_aligned_cancellation hc f g 0 (-y) hD M.t M.P M.hor
    (fun p hp => hL.rank_eq (hlabel p hp)) (U := U) hneg (hclear f hf hs 0 (-y))
  obtain ⟨G, _, hlim, _⟩ := (hg.stripBounds hc M.hu f 0 (-y)).exists_regular_limit
    hf hs hD M.offDiagonal hU hcancel
  let w := ((unitLineCoordinates M.u M.hu).symm (e v)).1
  let ζ := singletonLinePole D.hm M.x M.j M.c h w
  have hz : ζ.re ∈ Icc M.l M.r := by
    have heq : ζ.re = (singletonLinePole D.hm M.x M.j M.c h 0).re := by
      simp only [ζ, singletonLinePole_re]
    rw [heq]
    exact ⟨(M.hcross h hh).1.le, (M.hcross h hh).2.le⟩
  have ht := hlim w ζ hz
  simp_rw [← C.blockSum_eq_sum_slotTerm hc f g 0 (-y)] at ht
  exact ⟨_, D.tendsto_singletonGap_mul M.t M.P M.x M.u w M.hj M.hfirst M.notMem_crossings
    M.hpos M.hdir M.hsep M.hclose hh (C.blockSum hc f g 0 (-y)) (G w ζ) ht⟩

/-- Each crossing contributes the block sum with the same weights and with
unweighted coefficients replaced by their transverse residues. -/
theorem HasBlockStrip.shift (H : C.HasBlockStrip hc M g) (hL : D.HasDatumLabels S L)
    (hlabel : ∀ p ∈ M.P, L p.1 = L p.2) {f : Y → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    ∃ (B : D.alignedCrossings M.t M.P → HeightIntervalChart b) (x' : ∀ h, (B h).Centre)
      (L' : ∀ h, Fin (B h).k → PositiveRankCuspidalClass F),
      (∀ h, (B h).HasDatumLabels S (L' h) ∧ ∃ hr : D.d M.j = D.d h,
        D.IsCrossingChart M.x M.hu hr M.c (B h) (x' h)) ∧
      D.groupedEntry (M.centreAt M.r) (C.blockSum hc f g) =
        D.groupedEntry (M.centreAt M.l) (C.blockSum hc f g) + (2 * Real.pi : ℂ) •
        ∑ h ∈ (D.alignedCrossings M.t M.P).attach,
          (√((D.m M.j : ℝ) * (D.m h : ℝ) / ((D.m M.j : ℝ) + (D.m h : ℝ))) : ℂ) •
            (B h).groupedEntry (x' h) (C.blockSum hc f (fun i => D.transverseResidue M.j h (g i))) := by
  obtain ⟨U, hU, hg, hneg, hclear⟩ := H
  have H : C.HasBlockStrip hc M g := ⟨U, hU, hg, hneg, hclear⟩
  obtain ⟨B, x', L', hB, hshift⟩ := blockSum_shift hc hL hg M.hu hf hs hU M.hor hlabel hneg
    (hclear f hf hs) M.hj M.hfirst M.hpos M.hdir M.hsep M.hclose M.hlr M.hcross
  refine ⟨B, x', L', hB, hshift.trans ?_⟩
  congr 2
  refine Finset.sum_congr rfl fun h _ => ?_
  obtain ⟨hr, hchart⟩ := (hB h).2
  congr 1
  exact groupedEntry_residue_blockSum (B h) (x' h)
    (Eventually.of_forall (H.profileGapLimits hL hlabel h.property hchart)) hf hs

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
