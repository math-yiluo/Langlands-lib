import Langlands.Global.GeneralLinearResidualDatumResidueContinuity

/-! # The remaining denominator on a singleton crossing plane -/
noncomputable section
open Filter Langlands.Analysis MeasureTheory Set Submodule
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Langlands.Global.GeneralLinearResidual.HeightIntervalChart
variable {b : ℕ} (B : HeightIntervalChart b)
local notation "Z" => (Fin b → ℂ)
local notation "E" => IntervalCentreEuclideanSpace B.m B.d

/-- Distinct slot values on the real slice stay distinct over the whole plane. -/
theorem injective_planeParameter_of_zero {x : B.Centre}
    (hx : Function.Injective (B.planeParameter x 0)) (v : E) :
    Function.Injective (B.planeParameter x v) := by
  intro i j hij
  apply hx
  apply Complex.ext
  · simpa [planeParameter, intervalArray] using congrArg Complex.re hij
  · simp [planeParameter, intervalArray]

theorem norm_coordinateDifferenceProduct_zero_le (J : Finset (Fin b × Fin b))
    (x : B.Centre) (v : E) :
    ‖coordinateDifferenceProduct J 1 (B.planeParameter x 0)‖ ≤
      ‖coordinateDifferenceProduct J 1 (B.planeParameter x v)‖ := by
  simp only [coordinateDifferenceProduct, Complex.norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => ?_
  let z := B.planeParameter x v p.1 - B.planeParameter x v p.2 - 1
  have he : B.planeParameter x 0 p.1 - B.planeParameter x 0 p.2 - 1 = (z.re : ℂ) := by
    apply Complex.ext <;> simp [z, planeParameter, intervalArray]
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  exact Complex.abs_re_le_norm z

/-- Growth in the imaginary parameter is at most linear. -/
theorem one_add_norm_planeParameter_le (x : B.Centre) (v : E) :
    1 + ‖B.planeParameter x v‖ ≤ (1 + ‖B.planeParameter x 0‖) * (1 + ‖v‖) := by
  let e := intervalCentreEuclideanEquiv B.m B.d B.hm
  have hsub : ‖B.planeParameter x v - B.planeParameter x 0‖ ≤ ‖v‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    have he : (B.planeParameter x v - B.planeParameter x 0) i =
        ((e.symm v).val (B.slots i).1 : ℂ) * Complex.I := by
      simp [planeParameter, intervalArray, e]
    rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    have hv := PiLp.norm_apply_le (e (e.symm v)).val (B.slots i)
    change ‖(e.symm v).val (B.slots i).1‖ ≤ ‖e (e.symm v)‖ at hv
    rwa [e.apply_symm_apply] at hv
  have h := norm_le_norm_sub_add (B.planeParameter x v) (B.planeParameter x 0)
  nlinarith [mul_nonneg (norm_nonneg (B.planeParameter x 0)) (norm_nonneg v)]

namespace SingletonMove
variable {D : HeightIntervalChart b} (M : D.SingletonMove) {h : Fin D.k}

/-- The pair of first slots whose difference gives the crossed factor. -/
def gapPair (h : Fin D.k) : Fin b × Fin b :=
  (D.slots.symm ⟨M.j, ⟨0, D.hm M.j⟩⟩, D.slots.symm ⟨h, ⟨0, D.hm h⟩⟩)

theorem gapPair_mem (hh : h ∈ D.alignedCrossings M.t M.P) :
    M.gapPair h ∈ D.alignedPairs M.t M.P 1 := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hh
  obtain ⟨hp, ho⟩ := Finset.mem_filter.mp hp
  have he := M.hfirst p hp ho
  have htop : M.t M.j = M.t p.2 + 1 := by
    rw [D.alignedPoleOrder_eq] at ho
    split_ifs at ho with ha
    · unfold referenceLower at ha
      rw [he, M.hj] at ha
      omega
    · exact (ho rfl).elim
  refine Finset.mem_biUnion.mpr ⟨p, hp, (D.mem_pairFibre M.t).mpr ?_⟩
  simp [gapPair, referenceHeight, ← he, show M.t p.1 = M.t p.2 + 1 by rw [he, htop]]

/-- The coordinate product with just the crossed pair deleted. -/
def remainingDenominator (h : Fin D.k) : Z → ℂ :=
  coordinateDifferenceProduct ((D.alignedPairs M.t M.P 1).erase (M.gapPair h)) 1

theorem continuous_remainingDenominator (h : Fin D.k) : Continuous (M.remainingDenominator h) := by
  unfold remainingDenominator coordinateDifferenceProduct
  fun_prop

theorem denominator_eq (hh : h ∈ D.alignedCrossings M.t M.P) (s : Z) :
    D.alignedDenominator M.t M.P s = D.singletonGap M.j h s * M.remainingDenominator h s := by
  unfold alignedDenominator coordinateDifferenceProduct
  rw [← Finset.mul_prod_erase _ _ (M.gapPair_mem hh)]
  rfl

/-- Cancel the crossed factor on the punctured line and extend the resulting
identity to the crossing point by continuity. -/
theorem remainingDenominator_mul (hh : h ∈ D.alignedCrossings M.t M.P)
    (x : D.Centre) (u w : IntervalCentreEuclideanSpace D.m D.d) (ζ : ℂ) :
    let s := D.lineParameter x u w ζ
    M.remainingDenominator h s * D.alignedZeroProduct M.t M.P s =
      coordinateDifferenceProduct (D.alignedPairs M.t M.P 0) 0 s * M.otherGaps h s := by
  intro s
  let J := coordinateDifferenceProduct (D.alignedPairs M.t M.P 0) 0
  have hJ : Continuous J := by unfold J coordinateDifferenceProduct; fun_prop
  have hp := D.tendsto_perturbedLine x u w ζ
  refine tendsto_nhds_unique ((((M.continuous_remainingDenominator h).mul
    (D.differentiable_alignedZeroProduct M.t M.P).continuous).tendsto s).comp hp) ?_
  apply (((hJ.mul (M.continuous_otherGaps h)).tendsto s).comp hp).congr'
  filter_upwards [D.eventually_alignedDenominator_ne M.t M.P M.offDiagonal x u w ζ] with a ha
  let p := D.perturbedLine x u w ζ a
  have he : D.restrictBlocks p = p := D.restrictBlocks_perturbed _ _ _ _ _
  rw [M.denominator_eq hh] at ha
  have h₀ := D.aligned_product_identity M.t M.P p
  rw [he, D.alignedPoleProduct_eq_gaps M.t M.P M.hj M.hfirst, ← Finset.mul_prod_erase _ _ hh,
    ← alignedDenominator, M.denominator_eq hh] at h₀
  change J p * M.otherGaps h p = M.remainingDenominator h p * D.alignedZeroProduct M.t M.P p
  apply mul_left_cancel₀ (left_ne_zero_of_mul ha)
  rw [mul_left_comm, ← mul_assoc (D.singletonGap _ _ _)]
  exact h₀

theorem remainingDenominator_ne_zero (hh : h ∈ D.alignedCrossings M.t M.P)
    (v : IntervalCentreEuclideanSpace D.m D.d)
    (hv : Function.Injective (D.crossingParameter M.x M.hu M.j h M.c v)) :
    M.remainingDenominator h (D.crossingParameter M.x M.hu M.j h M.c v) ≠ 0 := by
  let w := ((unitLineCoordinates M.u M.hu).symm v).1
  let ζ := singletonLinePole D.hm M.x M.j M.c h w
  have he := M.remainingDenominator_mul hh M.x M.u w ζ
  apply left_ne_zero_of_mul (b := D.alignedZeroProduct M.t M.P (D.lineParameter M.x M.u w ζ))
  change M.remainingDenominator h (D.lineParameter M.x M.u w ζ) * _ ≠ 0
  rw [he]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun q hq => ?_) (M.otherGaps_ne_zero hh v)
  obtain ⟨p, hp, hq⟩ := Finset.mem_biUnion.mp hq
  have hn := M.offDiagonal p hp
  rw [← ((D.mem_pairFibre M.t).mp hq).1] at hn
  rw [sub_zero]
  exact sub_ne_zero.mpr fun eq => hn (congrArg (fun i => (D.slots i).1) (hv eq))

/-- On a crossing plane with distinct real slots the modulus of the
remaining denominator has a positive lower bound uniform in the heights. -/
theorem exists_remaining_lower (hh : h ∈ D.alignedCrossings M.t M.P)
    {B : HeightIntervalChart b} {x' : B.Centre} {hr : D.d M.j = D.d h}
    (hB : D.IsCrossingChart M.x M.hu hr M.c B x') (hx : Function.Injective (B.planeParameter x' 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v, δ ≤ ‖M.remainingDenominator h (B.planeParameter x' v)‖ := by
  refine ⟨‖M.remainingDenominator h (B.planeParameter x' 0)‖, norm_pos_iff.mpr ?_,
    B.norm_coordinateDifferenceProduct_zero_le _ x'⟩
  obtain ⟨e, he⟩ := hB.2
  rw [← he 0] at hx ⊢
  exact M.remainingDenominator_ne_zero hh _ hx

end SingletonMove
end Langlands.Global.GeneralLinearResidual.HeightIntervalChart
