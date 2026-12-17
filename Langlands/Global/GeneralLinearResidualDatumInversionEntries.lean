import Langlands.Global.GeneralLinearResidualDatumDominantEntries
import Langlands.Global.GeneralLinearResidualDatumWeylOrder
import Langlands.Group.GL.UpperBruhatFiltration

/-! # Inversion support of singleton jumps -/
noncomputable section
open Langlands.GeneralLinear Langlands.Analysis MeasureTheory Set NumberField
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Langlands.Global.GeneralLinearResidual
variable {b : ℕ} {α : Type*} (L : Fin b → α) (w : Equiv.Perm (Fin b))
local notation "Z" => (Fin b → ℂ)

/-- Only the same-label pairs reversed by the source-to-target permutation. -/
def dominantInversions : Finset (Fin b × Fin b) := dominantPairs L ∩ permutationInversions b w

theorem dominantInversions_subset : dominantInversions L w ⊆ dominantPairs L := Finset.inter_subset_left

/-- Enlarge the inversion clearing to the common clearing. -/
def completeInversionNumerator (R : Z → ℂ) (s : Z) : ℂ :=
  coordinateDifferenceProduct (dominantPairs L \ dominantInversions L w) 1 s * R s

/-- Residue when the selected gap is an inversion. -/
def inversionResidue (R : Z → ℂ) (j h : Fin b) (s : Z) : ℂ :=
  R s / coordinateDifferenceProduct ((dominantInversions L w).erase (j,h)) 1 s

variable {L} {j h : Fin b} {z : Fin b → ℝ} {s : Fin b → ℂ}

theorem IsDominantWall.residue_completeInversionNumerator (H : IsDominantWall L j h z)
    (hs : ∀ i, (s i).re = z i) (hgap : s j - s h = 1) (R : Z → ℂ) :
    dominantResidue L j h (completeInversionNumerator L w R) s =
      if w h < w j then inversionResidue L w R j h s else 0 := by
  let K := dominantPairs L \ dominantInversions L w
  have hm : (j,h) ∈ dominantInversions L w ↔ w h < w j := by
    rw [dominantInversions, Finset.mem_inter, mem_permutationInversions_iff]
    exact ⟨fun h => h.2.2, fun h => ⟨H.2.1, (mem_dominantPairs.mp H.2.1).1, h⟩⟩
  unfold dominantResidue completeInversionNumerator
  split_ifs with hw
  · have hn : (j,h) ∉ K := fun hp => (Finset.mem_sdiff.mp hp).2 (hm.mpr hw)
    have he : dominantCofactor L j h s = coordinateDifferenceProduct K 1 s *
        coordinateDifferenceProduct ((dominantInversions L w).erase (j,h)) 1 s := by
      have hk : K = (dominantPairs L).erase (j,h) \ (dominantInversions L w).erase (j,h) := by
        rw [← Finset.erase_sdiff_distrib, Finset.erase_eq_of_notMem hn]
      rw [hk]
      exact (Finset.prod_sdiff (Finset.erase_subset_erase _ (dominantInversions_subset L w))).symm
    obtain ⟨δ, hδ, hQ⟩ := H.cofactor_bound
    have hne := norm_pos_iff.mp (hδ.trans_le (hQ s hs))
    rw [he] at hne ⊢
    exact mul_div_mul_left _ _ (left_ne_zero_of_mul hne)
  · have hk : (j,h) ∈ K := Finset.mem_sdiff.mpr ⟨H.2.1, mt hm.mp hw⟩
    have he : coordinateDifferenceProduct K 1 s = 0 :=
      Finset.prod_eq_zero hk (sub_eq_zero.mpr hgap)
    rw [show coordinateDifferenceProduct (dominantPairs L \ dominantInversions L w) 1 s = 0 from he,
      zero_mul, zero_div]

theorem norm_coordinateDifferenceProduct_one_le (J : Finset (Fin b × Fin b)) (s : Z) :
    ‖coordinateDifferenceProduct J 1 s‖ ≤ (3 * (1 + ‖s‖)) ^ J.card := by
  rw [coordinateDifferenceProduct, Complex.norm_prod, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => ?_
  calc
    _ ≤ ‖s p.1 - s p.2‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ 3 * (1 + ‖s‖) := by
      rw [norm_one]
      linarith [norm_sub_le (s p.1) (s p.2), norm_le_pi_norm s p.1, norm_le_pi_norm s p.2, norm_nonneg s]

namespace DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)
    (g : Fin C.l → (Fin b → ℂ) → ℂ) (L : Fin b → α) (R : Fin C.l → (Fin b → ℂ) → ℂ)

/-- Clearing each coefficient only by its own same-label inversions. -/
def IsInversionNumerator : Prop :=
  let P := fun i => coordinateDifferenceProduct (dominantInversions L (C.weylSlot hc i)) 1
  (∃ U : Set Z, IsOpen U ∧ (∀ s : Z, Antitone (fun i => (s i).re) → s ∈ U) ∧
    ∀ i, DifferentiableOn ℂ (R i) U ∧ ∀ s ∈ U, P i s ≠ 0 → R i s = P i s * g i s) ∧
  ∀ T : ℝ, ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ s : Z, Antitone (fun i => (s i).re) →
    (∀ i, |(s i).re| ≤ T) → ∀ i, ‖R i s‖ ≤ A * (1 + ‖s‖) ^ N

variable {C hc g L R}

theorem IsInversionNumerator.complete (H : C.IsInversionNumerator hc g L R) :
    C.IsDominantNumerator g L (fun i => completeInversionNumerator L (C.weylSlot hc i) (R i)) := by
  let K := fun i => dominantPairs L \ dominantInversions L (C.weylSlot hc i)
  constructor
  · obtain ⟨U, ho, hU, hR⟩ := H.1
    refine ⟨U, ho, hU, fun i => ⟨?_, ?_⟩⟩
    · have hd : Differentiable ℂ (coordinateDifferenceProduct (K i) 1) := by
        unfold coordinateDifferenceProduct
        fun_prop
      exact hd.differentiableOn.mul (hR i).1
    · intro s hs hne
      have he : coordinateDifferenceProduct (dominantPairs L) 1 s =
          coordinateDifferenceProduct (K i) 1 s *
            coordinateDifferenceProduct (dominantInversions L (C.weylSlot hc i)) 1 s :=
        (Finset.prod_sdiff (dominantInversions_subset L _)).symm
      dsimp only [completeInversionNumerator]
      rw [he, (hR i).2 s hs (right_ne_zero_of_mul (he ▸ hne)), mul_assoc]
  · intro T
    obtain ⟨A, N, hA, hR⟩ := H.2 T
    let m := (dominantPairs L).card
    refine ⟨3 ^ m * A, m + N, by positivity, fun s hs hb i => ?_⟩
    dsimp only [completeInversionNumerator]
    rw [norm_mul]
    have hcard : (K i).card ≤ m := Finset.card_le_card Finset.sdiff_subset
    have h1 : 1 ≤ 3 * (1 + ‖s‖) := by linarith [norm_nonneg s]
    refine (mul_le_mul ((norm_coordinateDifferenceProduct_one_le (K i) s).trans
      (pow_le_pow_right₀ h1 hcard)) (hR s hs hb i) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_pow, pow_add]
    ring

/-- In the integral of the quotient on the first wall, all permutations
preserving the order of the two slots drop out. -/
theorem IsInversionNumerator.dominantEntry_eq_sum (H : C.IsInversionNumerator hc g L R)
    {B : HeightIntervalChart b} {y : B.Centre} (hB : B.MatchesRanks d)
    (hz : IsDominantWall L j h z) (hy : ∀ v i, (B.planeParameter y v i).re = z i)
    (hgap : ∀ v, B.planeParameter y v j - B.planeParameter y v h = 1)
    {f : (Fin b → ℝ) → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    C.dominantEntry hc L (fun i => completeInversionNumerator L (C.weylSlot hc i) (R i)) f j h B y =
      ∑ i ∈ Finset.univ.filter (fun i => C.weylSlot hc i h < C.weylSlot hc i j),
        B.planeEntry y (C.weylOrder hc i) (C.weightedPlaneKernel i B f y
          (fun v => inversionResidue L (C.weylSlot hc i) (R i) j h (B.planeParameter y v))) := by
  rw [H.complete.dominantEntry_eq_sum hz hy hc hB hf hs, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := fun v => hz.residue_completeInversionNumerator (C.weylSlot hc i) (hy v) (hgap v) (R i)
  by_cases hw : C.weylSlot hc i h < C.weylSlot hc i j
  · rw [ite_eq_left hw]
    exact congrArg (fun t => B.planeEntry y (C.weylOrder hc i) (C.weightedPlaneKernel i B f y t))
      (funext fun v => (he v).trans (ite_eq_left hw))
  · rw [ite_eq_right hw]
    funext p q
    simp [HeightIntervalChart.planeEntry, weightedPlaneKernel, he, hw]

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
