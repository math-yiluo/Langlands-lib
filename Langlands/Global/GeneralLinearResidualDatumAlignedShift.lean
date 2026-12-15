import Langlands.Global.GeneralLinearResidualDatumAlignedWall

/-! # Residue formula for a grouped sum on an aligned strip -/
noncomputable section
open Complex Langlands.Analysis MeasureTheory Set Submodule NumberField
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Langlands.Global.GeneralLinearResidual
namespace HeightIntervalChart
variable {b : ℕ} (D : HeightIntervalChart b) (t : Fin D.k → ℤ) (P : Finset (Fin D.k × Fin D.k))
local notation "E" => IntervalCentreEuclideanSpace D.m D.d

/-- Second indices of the pairs with a possible pole after cancellation. -/
def alignedCrossings : Finset (Fin D.k) :=
  (P.filter fun p => D.alignedPoleOrder t p ≠ 0).image Prod.snd

theorem alignedPoleProduct_eq_singleton {j : Fin D.k} (hj : D.m j = 1)
    (hfirst : ∀ p ∈ P, D.alignedPoleOrder t p ≠ 0 → p.1 = j)
    (x : D.Centre) (u w : E) (ζ : ℂ) :
    D.alignedPoleProduct t P (D.lineParameter x u w ζ) =
      ∏ h ∈ D.alignedCrossings t P, singletonLineFactor D.hm x u j h w ζ := by
  have hfst (p) (hp : p ∈ P.filter fun p => D.alignedPoleOrder t p ≠ 0) : p.1 = j :=
    hfirst p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  have hinj : InjOn Prod.snd (↑(P.filter fun p => D.alignedPoleOrder t p ≠ 0) : Set (Fin D.k × Fin D.k)) := by
    intro p hp q hq he
    exact Prod.ext ((hfst _ hp).trans (hfst _ hq).symm) he
  unfold alignedCrossings alignedPoleProduct
  rw [Finset.prod_image hinj]
  refine (Finset.prod_subset (Finset.filter_subset (fun p => D.alignedPoleOrder t p ≠ 0) P) ?_).symm.trans ?_
  · intro p hp hn
    have hz : D.alignedPoleOrder t p = 0 := by
      by_contra hne
      exact hn (Finset.mem_filter.mpr ⟨hp, hne⟩)
    rw [hz, pow_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hne := (Finset.mem_filter.mp hp).2
    rw [D.alignedPoleOrder_eq] at hne ⊢
    split_ifs with h
    · rw [pow_one, hfst p hp]
      have htop : t j = t p.2 + 1 := by
        unfold referenceLower at h
        rw [hfst p hp, hj] at h
        omega
      simp [intervalShift, lineParameter, intervalArray, intervalExponent, singletonLineFactor, htop]
      ring
    · exact (hne (ite_eq_right h)).elim

end HeightIntervalChart

namespace DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} {C : DatumGramContour F a d hd}
    {D : HeightIntervalChart b} {f : (Fin b → ℝ) → ℂ} {x : D.Centre}
    {u : IntervalCentreEuclideanSpace D.m D.d} {hu : ‖u‖ = 1} {l r : ℝ}
    {t : Fin D.k → ℤ} {P : Finset (Fin D.k × Fin D.k)} {U : Set (Fin b → ℂ)}
    {W : Finset (Equiv.Perm (Fin b))}
local notation "Y" => (Fin b → ℝ)

theorem HasAlignedStripBounds.integral_eq {term : Equiv.Perm (Fin b) → (Fin b → ℂ) → ℂ}
    (h : C.HasAlignedStripBounds f x hu l r t P U W term)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (hD : D.MatchesRanks d)
    (hP : ∀ p ∈ P, p.1 ≠ p.2) (hU : IsOpen U)
    (hc : HasPermutationCancellation (D.alignedPairs t P 0) (D.alignedPairs t P 1) W term U)
    (hn : ∀ p ∈ P, D.alignedPoleOrder t p = 0) (hlr : l ≤ r) :
    (∫ v, D.wallPermutationSum x u r W term v) = ∫ v, D.wallPermutationSum x u l W term v := by
  obtain ⟨g, hg, hwall⟩ := h.exists_wall_sum hf hs hD hP hU hc
  have hp (s) : D.alignedPoleProduct t P s = 1 :=
    Finset.prod_eq_one fun p hmem => by rw [hn p hmem, pow_zero]
  simp only [hp, div_one] at hwall
  rw [← integral_congr_ae (hwall r (right_mem_Icc.mpr hlr)),
    ← integral_congr_ae (hwall l (left_mem_Icc.mpr hlr))]
  exact hg.integral_eq hlr

theorem exists_aligned_wall_shift
    (term : Y → Y → Equiv.Perm (Fin b) → (Fin b → ℂ) → ℂ)
    (hb : ∀ y z, C.HasAlignedStripBounds f x hu l r t P U W (term y z))
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (hD : D.MatchesRanks d)
    (hP : ∀ p ∈ P, p.1 ≠ p.2) (hU : IsOpen U)
    (hc : ∀ y z, HasPermutationCancellation (D.alignedPairs t P 0) (D.alignedPairs t P 1) W (term y z) U)
    {j : Fin D.k} (hj : D.m j = 1) (hfirst : ∀ p ∈ P, D.alignedPoleOrder t p ≠ 0 → p.1 = j)
    {c : ℝ} (hpos : 0 < c) (hdir : ∀ h ≠ j, intervalCentreDifference D.hm j h u = c)
    (hsep : Set.InjOn x.val (D.alignedCrossings t P))
    (hclose : ∀ i ∈ D.alignedCrossings t P, ∀ h ∈ D.alignedCrossings t P, |x.val i - x.val h| < 1 / 2)
    (hlr : l ≤ r) (hrank : ∀ h : D.alignedCrossings t P, D.d j = D.d h)
    (hcross : ∀ h ∈ D.alignedCrossings t P, l < (singletonLinePole D.hm x j c h 0).re ∧
      (singletonLinePole D.hm x j c h 0).re < r) :
    ∃ g : Y → Y → (ℝ ∙ u)ᗮ → ℂ → ℂ, (∀ y z, IsRegularIntervalStrip hu l r (g y z)) ∧
      (∀ y z, ∀ a ∈ Icc l r, intervalCentreWallIntegrand hu
        (fun w ζ => g y z w ζ / ∏ h ∈ D.alignedCrossings t P, singletonLineFactor D.hm x u j h w ζ) a
          =ᵐ[volume] D.wallPermutationSum x u a W (term y z)) ∧
      groupedPlanePairing (fun y z => D.wallPermutationSum x u r W (term y z)) =
        groupedPlanePairing (fun y z => D.wallPermutationSum x u l W (term y z)) + (2 * Real.pi : ℂ) •
          ∑ h ∈ (D.alignedCrossings t P).attach,
            (√((D.m j : ℝ) * (D.m h : ℝ) / ((D.m j : ℝ) + (D.m h : ℝ))) : ℂ) •
              groupedPlanePairing (fun y z (v : (ℝ ∙ intervalCentreDifferenceUnitNormal D.hm (hrank h))ᗮ) =>
                singletonPlaneResidueCoefficient D.hm x j hu c
                (D.alignedCrossings t P) (g y z) h v) := by
  choose g hg hwall using fun y z => (hb y z).exists_wall_sum hf hs hD hP hU (hc y z)
  simp only [D.alignedPoleProduct_eq_singleton t P hj hfirst] at hwall
  refine ⟨g, hg, hwall, ?_⟩
  have hjS : j ∉ D.alignedCrossings t P := by
    intro he
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp he
    obtain ⟨hp, hn⟩ := Finset.mem_filter.mp hp
    exact hP p hp ((hfirst p hp hn).trans he.symm)
  have H := groupedPlanePairing_shift D.hm x hj hu hpos hdir (D.alignedCrossings t P) hjS hsep hclose
    hlr g hrank hcross hg
  have he (a) (ha : a ∈ Icc l r) : groupedPlanePairing (fun y z => intervalCentreWallIntegrand hu
      (fun w ζ => g y z w ζ / ∏ h ∈ D.alignedCrossings t P, singletonLineFactor D.hm x u j h w ζ) a) =
      groupedPlanePairing (fun y z => D.wallPermutationSum x u a W (term y z)) := by
    funext y z
    exact congrArg (starRingEnd ℂ) (integral_congr_ae (hwall y z a ha))
  rw [← he r (right_mem_Icc.mpr hlr), ← he l (left_mem_Icc.mpr hlr)]
  exact H

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
