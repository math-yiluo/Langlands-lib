import Langlands.Global.GeneralLinearResidualDatumAlignedLimit

/-! # Singleton residues as transverse limits of the original sum -/
noncomputable section
open Complex Filter Langlands.Analysis MeasureTheory Set Submodule NumberField
open scoped Topology
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Langlands.Global.GeneralLinearResidual
namespace HeightIntervalChart
variable {b : ℕ} (D : HeightIntervalChart b)
local notation "E" => IntervalCentreEuclideanSpace D.m D.d

/-- The difference between the top entries of the two intervals, less one. -/
def singletonGap (j h : Fin D.k) (s : Fin b → ℂ) : ℂ :=
  s (D.slots.symm ⟨j, ⟨0, D.hm j⟩⟩) - s (D.slots.symm ⟨h, ⟨0, D.hm h⟩⟩) - 1

theorem singletonGap_lineParameter (j h : Fin D.k) (x : D.Centre) (u w : E) (ζ : ℂ) :
    D.singletonGap j h (D.lineParameter x u w ζ) = singletonLineFactor D.hm x u j h w ζ := by
  simp [singletonGap, lineParameter, intervalArray, singletonLineFactor, intervalExponent]
  ring

/-- The transverse limit after multiplication by one gap. This definition is
used at points where the corresponding punctured limit exists. -/
def transverseResidue (j h : Fin D.k) (T : (Fin b → ℂ) → ℂ) (s : Fin b → ℂ) : ℂ :=
  limUnder (𝓝[≠] (0 : ℂ)) fun z => D.singletonGap j h (s + z • D.blockDirection) *
    T (s + z • D.blockDirection)

variable (t : Fin D.k → ℤ) (P : Finset (Fin D.k × Fin D.k))

theorem alignedPoleProduct_eq_gaps {j : Fin D.k} (hj : D.m j = 1)
    (hfirst : ∀ p ∈ P, D.alignedPoleOrder t p ≠ 0 → p.1 = j) (s : Fin b → ℂ) :
    D.alignedPoleProduct t P s = ∏ h ∈ D.alignedCrossings t P, D.singletonGap j h s := by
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
      simp only [intervalShift, singletonGap, htop, Int.cast_add, Int.cast_one]
      ring
    · exact (hne (ite_eq_right h)).elim

theorem notMem_alignedCrossings (hP : ∀ p ∈ P, p.1 ≠ p.2)
    {j : Fin D.k} (hfirst : ∀ p ∈ P, D.alignedPoleOrder t p ≠ 0 → p.1 = j) :
    j ∉ D.alignedCrossings t P := by
  intro he
  obtain ⟨p, hp, he⟩ := Finset.mem_image.mp he
  obtain ⟨hp, hn⟩ := Finset.mem_filter.mp hp
  exact hP p hp ((hfirst p hp hn).trans he.symm)

/-- At a separated singleton crossing the other gaps stay nonzero locally,
so the limit with all gaps removed determines the one with just one removed. -/
theorem tendsto_singletonGap_mul (x : D.Centre) (u w : E) {j : Fin D.k} (hj : D.m j = 1)
    (hfirst : ∀ p ∈ P, D.alignedPoleOrder t p ≠ 0 → p.1 = j)
    (hjS : j ∉ D.alignedCrossings t P)
    {c : ℝ} (hpos : 0 < c) (hdir : ∀ h ≠ j, intervalCentreDifference D.hm j h u = c)
    (hsep : Set.InjOn x.val (D.alignedCrossings t P))
    (hclose : ∀ i ∈ D.alignedCrossings t P, ∀ h ∈ D.alignedCrossings t P, |x.val i - x.val h| < 1 / 2)
    {h : Fin D.k} (hh : h ∈ D.alignedCrossings t P) (T : (Fin b → ℂ) → ℂ) (a : ℂ) :
    let ζ := singletonLinePole D.hm x j c h w
    let s := D.perturbedLine x u w ζ
    Tendsto (fun z => D.alignedPoleProduct t P (s z) * T (s z)) (𝓝[≠] 0) (𝓝 a) →
    Tendsto (fun z => D.singletonGap j h (s z) * T (s z)) (𝓝[≠] 0)
      (𝓝 (a / ∏ i ∈ (D.alignedCrossings t P).erase h, singletonLineFactor D.hm x u j i w ζ)) := by
  intro ζ s ht
  let S := D.alignedCrossings t P
  let R := fun y => ∏ i ∈ S.erase h, D.singletonGap j i y
  have hR : Continuous R := by unfold R singletonGap; fun_prop
  have hlim : Tendsto (fun z => R (s z)) (𝓝[≠] 0)
      (𝓝 (∏ i ∈ S.erase h, singletonLineFactor D.hm x u j i w ζ)) := by
    simpa only [R, Function.comp_def, singletonGap_lineParameter] using
      (hR.tendsto _).comp (D.tendsto_perturbedLine x u w ζ)
  have hne : ∏ i ∈ S.erase h, singletonLineFactor D.hm x u j i w ζ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    obtain ⟨hih, hi⟩ := Finset.mem_erase.mp hi
    have hij : i ≠ j := by rintro rfl; exact hjS hi
    rw [singletonLineFactor_eq_mul_sub D.hm x u hj hpos.ne' (hdir i hij)]
    refine mul_ne_zero (ofReal_ne_zero.mpr hpos.ne') (sub_ne_zero.mpr fun e => hih ?_)
    exact singletonLinePole_injOn_of_close D.hm x j hpos.ne' S hsep hclose w hi hh e.symm
  apply (ht.div hlim hne).congr'
  filter_upwards [hlim.eventually (eventually_ne_nhds hne)] with z hz
  change D.alignedPoleProduct t P (s z) * T (s z) / R (s z) = _
  rw [D.alignedPoleProduct_eq_gaps t P hj hfirst, ← Finset.mul_prod_erase _ _ hh]
  change D.singletonGap j h (s z) * R (s z) * T (s z) / R (s z) = _
  rw [mul_right_comm, mul_div_cancel_right₀ _ hz]

/-- The spectral parameter at the singleton crossing on the line determined by `v`. -/
def crossingParameter (x : D.Centre) {u : E} (hu : ‖u‖ = 1) (j h : Fin D.k) (c : ℝ)
    (v : E) : Fin b → ℂ :=
  let w := ((unitLineCoordinates u hu).symm v).1
  D.lineParameter x u w (singletonLinePole D.hm x j c h w)

theorem transverseResidue_eq (x : D.Centre) {u : E} (hu : ‖u‖ = 1)
    {j : Fin D.k} (hj : D.m j = 1)
    (hfirst : ∀ p ∈ P, D.alignedPoleOrder t p ≠ 0 → p.1 = j)
    (hjS : j ∉ D.alignedCrossings t P)
    {c : ℝ} (hpos : 0 < c) (hdir : ∀ h ≠ j, intervalCentreDifference D.hm j h u = c)
    (hsep : Set.InjOn x.val (D.alignedCrossings t P))
    (hclose : ∀ i ∈ D.alignedCrossings t P, ∀ h ∈ D.alignedCrossings t P, |x.val i - x.val h| < 1 / 2)
    {h : Fin D.k} (hh : h ∈ D.alignedCrossings t P) {l r : ℝ}
    (hcross : l < (singletonLinePole D.hm x j c h 0).re ∧ (singletonLinePole D.hm x j c h 0).re < r)
    (T : (Fin b → ℂ) → ℂ) (g : (ℝ ∙ u)ᗮ → ℂ → ℂ)
    (ht : ∀ (w : (ℝ ∙ u)ᗮ) (ζ : ℂ), ζ.re ∈ Icc l r →
        Tendsto (fun z => let s := D.perturbedLine x u w ζ z
                          D.alignedPoleProduct t P s * T s) (𝓝[≠] 0) (𝓝 (g w ζ))) (v : E) :
    D.transverseResidue j h T (D.crossingParameter x hu j h c v) =
      singletonPlaneResidueCoefficient D.hm x j hu c (D.alignedCrossings t P) g h v := by
  let w := ((unitLineCoordinates u hu).symm v).1
  let ζ := singletonLinePole D.hm x j c h w
  have hre : ζ.re = (singletonLinePole D.hm x j c h 0).re := by simp only [ζ, singletonLinePole_re]
  have hm : ζ.re ∈ Icc l r := hre.symm ▸ (show (singletonLinePole D.hm x j c h 0).re ∈ Icc l r from
    ⟨hcross.1.le, hcross.2.le⟩)
  exact (D.tendsto_singletonGap_mul t P x u w hj hfirst hjS hpos hdir hsep hclose hh T
    (g w ζ) (ht w ζ hm)).limUnder_eq

end HeightIntervalChart

namespace DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} {C : DatumGramContour F a d hd}
    {D : HeightIntervalChart b} {f : (Fin b → ℝ) → ℂ} {x : D.Centre}
    {u : IntervalCentreEuclideanSpace D.m D.d} {hu : ‖u‖ = 1} {l r : ℝ}
    {t : Fin D.k → ℤ} {P : Finset (Fin D.k × Fin D.k)} {U : Set (Fin b → ℂ)}
    {W : Finset (Equiv.Perm (Fin b))}
local notation "Y" => (Fin b → ℝ)
/-- The grouped contour shift with residues expressed solely in terms of the input sum. -/
theorem aligned_wall_shift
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
      groupedPlanePairing (fun y z => D.wallPermutationSum x u r W (term y z)) =
        groupedPlanePairing (fun y z => D.wallPermutationSum x u l W (term y z)) + (2 * Real.pi : ℂ) •
          ∑ h ∈ (D.alignedCrossings t P).attach,
            (√((D.m j : ℝ) * (D.m h : ℝ) / ((D.m j : ℝ) + (D.m h : ℝ))) : ℂ) •
              groupedPlanePairing (fun y z (v : (ℝ ∙ intervalCentreDifferenceUnitNormal D.hm (hrank h))ᗮ) =>
                D.transverseResidue j h (fun s => ∑ i ∈ W, term y z i s)
                  (D.crossingParameter x hu j h c v)) := by
  choose g hg hlim hwall using fun y z => (hb y z).exists_regular_limit hf hs hD hP hU (hc y z)
  simp only [D.alignedPoleProduct_eq_singleton t P hj hfirst] at hwall
  have hjS := D.notMem_alignedCrossings t P hP hfirst
  have H := groupedPlanePairing_shift D.hm x hj hu hpos hdir (D.alignedCrossings t P) hjS hsep hclose
    hlr g hrank hcross hg
  have he (a) (ha : a ∈ Icc l r) : groupedPlanePairing (fun y z => intervalCentreWallIntegrand hu
      (fun w ζ => g y z w ζ / ∏ h ∈ D.alignedCrossings t P, singletonLineFactor D.hm x u j h w ζ) a) =
      groupedPlanePairing (fun y z => D.wallPermutationSum x u a W (term y z)) := by
    funext y z
    exact congrArg (starRingEnd ℂ) (integral_congr_ae (hwall y z a ha))
  rw [← he r (right_mem_Icc.mpr hlr), ← he l (left_mem_Icc.mpr hlr)]
  refine H.trans ?_
  congr 2
  refine Finset.sum_congr rfl fun h _ => ?_
  congr 1
  apply congrArg groupedPlanePairing
  funext y z v
  exact (D.transverseResidue_eq t P x hu hj hfirst hjS hpos hdir hsep hclose h.property
    (hcross h h.property) (fun s => ∑ i ∈ W, term y z i s) (g y z) (hlim y z) v).symm

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
