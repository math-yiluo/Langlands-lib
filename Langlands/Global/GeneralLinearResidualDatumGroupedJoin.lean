import Langlands.Global.GeneralLinearResidualDatumAlignedResidue
import Langlands.Global.GeneralLinearResidualDatumIntervalLabels

/-! # Grouped residue integrals on shorter labelled interval charts -/
noncomputable section
open Complex Langlands.Analysis MeasureTheory Set Submodule NumberField
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Langlands.Global.GeneralLinearResidual.HeightIntervalChart
variable {b : ℕ} (D : HeightIntervalChart b)
local notation "E" => IntervalCentreEuclideanSpace D.m D.d
local notation "Y" => (Fin b → ℝ)

/-- Pairing of a function of two translations and the spectral parameter,
restricted to the plane at the indicated real centre. -/
def groupedEntry (x : D.Centre) (T : Y → Y → (Fin b → ℂ) → ℂ) : Y → Y → ℂ :=
  groupedPlanePairing fun y z v => T y z (D.planeParameter x v)

/-- A shorter chart parametrizing the singleton crossing by a linear isometry
on the imaginary directions, with the original spectral slots unchanged. -/
def IsCrossingChart (x : D.Centre) {u : E} (hu : ‖u‖ = 1) {j h : Fin D.k}
    (hrank : D.d j = D.d h) (c : ℝ) (B : HeightIntervalChart b) (x' : B.Centre) : Prop :=
  B.k + 1 = D.k ∧ ∃ e : IntervalCentreEuclideanSpace B.m B.d ≃ₗᵢ[ℝ]
      (ℝ ∙ intervalCentreDifferenceUnitNormal D.hm hrank)ᗮ,
    ∀ v, D.crossingParameter x hu j h c (e v) = B.planeParameter x' v

variable {D}

theorem IsCrossingChart.groupedEntry_eq {x : D.Centre} {u : E} {hu : ‖u‖ = 1} {j h : Fin D.k}
    {hrank : D.d j = D.d h} {c : ℝ} {B : HeightIntervalChart b} {x' : B.Centre}
    (H : D.IsCrossingChart x hu hrank c B x') (T : Y → Y → (Fin b → ℂ) → ℂ) :
    groupedPlanePairing (fun y z (v : (ℝ ∙ intervalCentreDifferenceUnitNormal D.hm hrank)ᗮ) =>
        T y z (D.crossingParameter x hu j h c v)) = B.groupedEntry x' T := by
  obtain ⟨e, he⟩ := H.2
  have hm : MeasurableEmbedding e := e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  funext y z
  unfold groupedEntry groupedPlanePairing
  rw [← e.measurePreserving.integral_comp hm]
  simp only [he]

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {d : Fin b → ℕ}
    {S : ∀ i, CuspidalOperatorRealization F (d i)} {L : Fin D.k → PositiveRankCuspidalClass F}

theorem HasDatumLabels.rank_eq (hL : D.HasDatumLabels S L) {j h : Fin D.k}
    (heq : L j = L h) : D.d j = D.d h := by rw [hL.1, hL.1 h, heq]

theorem HasDatumLabels.exists_crossingChart (hL : D.HasDatumLabels S L)
    (x : D.Centre) {u : E} (hu : ‖u‖ = 1) {j h : Fin D.k} (hj : D.m j = 1)
    (hne : j ≠ h) (heq : L j = L h) {c : ℝ} (hc : 0 < c)
    (hdir : intervalCentreDifference D.hm j h u = c) :
    ∃ (B : HeightIntervalChart b) (x' : B.Centre) (L' : Fin B.k → PositiveRankCuspidalClass F),
      B.HasDatumLabels S L' ∧ D.IsCrossingChart x hu (hL.rank_eq heq) c B x' := by
  subst c
  have hrank := hL.rank_eq heq
  obtain ⟨k, hk, m, r, hm, hd, slots⟩ := D
  cases k with
  | zero => exact (Nat.lt_irrefl _ hk).elim
  | succ n =>
    change Fin (n + 1) at j h
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne.symm
    let B := joinedHeightIntervalChart hm hd slots j i
    let x₀ := singletonCrossingBase hm x j (j.succAbove i) u
    let x' := intervalCentreJoinBase hm j i hrank x₀ (singletonCrossingBase_difference hm x hj hc)
    let e := intervalCentreJoinIsometry hm j i hrank
    refine ⟨B, x', L ∘ j.succAbove, joined_labels S hm hd slots j i hL heq, rfl, e, ?_⟩
    intro v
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

namespace Langlands.Global.GeneralLinearResidual.DatumGramContour
variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    {a b : ℕ} {d : Fin b → ℕ} {hd : ∑ i, (d i + 1) = a + 1} {C : DatumGramContour F a d hd}
    {D : HeightIntervalChart b} {f : (Fin b → ℝ) → ℂ} {x : D.Centre}
    {u : IntervalCentreEuclideanSpace D.m D.d} {hu : ‖u‖ = 1} {l r : ℝ}
    {t : Fin D.k → ℤ} {P : Finset (Fin D.k × Fin D.k)} {U : Set (Fin b → ℂ)}
    {W : Finset (Equiv.Perm (Fin b))} {S : ∀ i, CuspidalOperatorRealization F (d i)}
    {L : Fin D.k → PositiveRankCuspidalClass F}
local notation "Y" => (Fin b → ℝ)

/-- Shift a labelled grouped pairing, with every crossed integral written on a
labelled plane of one fewer interval. -/
theorem groupedEntry_shift (hL : D.HasDatumLabels S L)
    (term : Y → Y → Equiv.Perm (Fin b) → (Fin b → ℂ) → ℂ)
    (hb : ∀ y z, C.HasAlignedStripBounds f x hu l r t P U W (term y z))
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (hP : ∀ p ∈ P, p.1 ≠ p.2) (hU : IsOpen U)
    (hc : ∀ y z, HasPermutationCancellation (D.alignedPairs t P 0) (D.alignedPairs t P 1) W (term y z) U)
    {j : Fin D.k} (hj : D.m j = 1) (hfirst : ∀ p ∈ P, D.alignedPoleOrder t p ≠ 0 → p.1 = j)
    {c : ℝ} (hpos : 0 < c) (hdir : ∀ h ≠ j, intervalCentreDifference D.hm j h u = c)
    (hsep : Set.InjOn x.val (D.alignedCrossings t P))
    (hclose : ∀ i ∈ D.alignedCrossings t P, ∀ h ∈ D.alignedCrossings t P, |x.val i - x.val h| < 1 / 2)
    (hlr : l ≤ r) (heq : ∀ h : D.alignedCrossings t P, L j = L h)
    (hcross : ∀ h ∈ D.alignedCrossings t P, l < (singletonLinePole D.hm x j c h 0).re ∧
      (singletonLinePole D.hm x j c h 0).re < r) :
    let T := fun y z s => ∑ i ∈ W, term y z i s
    let e := intervalCentreEuclideanEquiv D.m D.d D.hm
    ∃ (B : D.alignedCrossings t P → HeightIntervalChart b) (x' : ∀ h, (B h).Centre)
      (L' : ∀ h, Fin (B h).k → PositiveRankCuspidalClass F),
      (∀ h, (B h).HasDatumLabels S (L' h) ∧
        D.IsCrossingChart x hu (hL.rank_eq (heq h)) c (B h) (x' h)) ∧
      D.groupedEntry (x + r • e.symm u) T = D.groupedEntry (x + l • e.symm u) T + (2 * Real.pi : ℂ) •
        ∑ h ∈ (D.alignedCrossings t P).attach,
          (√((D.m j : ℝ) * (D.m h : ℝ) / ((D.m j : ℝ) + (D.m h : ℝ))) : ℂ) •
            (B h).groupedEntry (x' h) (fun y z => D.transverseResidue j h (T y z)) := by
  intro T e
  have hjS := D.notMem_alignedCrossings t P hP hfirst
  have hne (h : D.alignedCrossings t P) : j ≠ h.val := fun he => hjS (he.symm ▸ h.property)
  choose B x' L' hjoin using fun h : D.alignedCrossings t P =>
    hL.exists_crossingChart x hu hj (hne h) (heq h) hpos (hdir h (hne h).symm)
  refine ⟨B, x', L', hjoin, ?_⟩
  have H := aligned_wall_shift term hb hf hs (D.matchesRanks_of_labels S hL) hP hU hc hj hfirst
    hpos hdir hsep hclose hlr (fun h => hL.rank_eq (heq h)) hcross
  refine H.trans ?_
  change D.groupedEntry (x + l • e.symm u) T + (2 * Real.pi : ℂ) • _ = _
  congr 2
  refine Finset.sum_congr rfl fun h _ => ?_
  congr 1
  exact (hjoin h).2.groupedEntry_eq (fun y z => D.transverseResidue j h (T y z))

end Langlands.Global.GeneralLinearResidual.DatumGramContour
