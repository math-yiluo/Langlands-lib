import Langlands.Global.GeneralLinearResidualDatumAlignedStrip

/-! # Recovery of the original permutation sum on every interval wall -/
noncomputable section
open Complex Langlands.Analysis MeasureTheory Metric Set Submodule NumberField
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Langlands.Global.GeneralLinearResidual
namespace HeightIntervalChart
variable {b : ℕ} (D : HeightIntervalChart b)
local notation "E" => IntervalCentreEuclideanSpace D.m D.d
local notation "eD" => intervalCentreEuclideanEquiv D.m D.d D.hm

theorem ae_separated_centres : ∀ᵐ v : E, Function.Injective ((eD).symm v).val := by
  suffices h : ∀ᵐ v : E, ∀ i j : Fin D.k, i ≠ j → ((eD).symm v).val i ≠ ((eD).symm v).val j by
    filter_upwards [h] with v hv i j hij
    exact of_not_not fun hn => hv i j hn hij
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases h : i = j
  · exact Filter.Eventually.of_forall fun _ hn => (hn h).elim
  let w := fun j => ((D.m j * D.d j : ℕ) : ℝ)
  have hw (j) : 0 < w j := by
    unfold w
    exact_mod_cast Nat.mul_pos (D.hm j) (D.hd j)
  let y : D.Centre := ⟨Pi.single i (w j) - Pi.single j (w i), by
    change intervalCentreForm D.m D.d _ = 0
    simp [intervalCentreForm_apply, Pi.single_apply, ite_mul, sub_mul, Finset.sum_sub_distrib, w, mul_comm]⟩
  let K := LinearMap.ker (intervalCentreDifference (d := D.d) D.hm i j).toLinearMap
  have hK : K ≠ ⊤ := by
    intro he
    have ht : (eD) y ∈ K := he ▸ Submodule.mem_top
    change intervalCentreDifference D.hm i j ((eD) y) = 0 at ht
    rw [intervalCentreDifference_apply, LinearEquiv.symm_apply_apply] at ht
    simp [y, h, Ne.symm h] at ht
    linarith [hw i, hw j]
  filter_upwards [compl_mem_ae_iff.mpr (Measure.addHaar_submodule volume K hK)] with v hv _
  intro he
  exact hv (show intervalCentreDifference D.hm i j v = 0 from sub_eq_zero.mpr he)

variable (t : Fin D.k → ℤ) (P : Finset (Fin D.k × Fin D.k))

theorem ae_aligned_products_ne (hP : ∀ p ∈ P, p.1 ≠ p.2) (x : D.Centre) :
    ∀ᵐ v : E, D.alignedDenominator t P (D.planeParameter x v) ≠ 0 ∧
      D.alignedPoleProduct t P (D.planeParameter x v) ≠ 0 := by
  filter_upwards [D.ae_separated_centres] with v hv
  constructor
  · refine Finset.prod_ne_zero_iff.mpr fun q hq => ?_
    obtain ⟨p, hp, hq⟩ := Finset.mem_biUnion.mp hq
    have hne := hP p hp
    rw [← ((D.mem_pairFibre t).mp hq).1] at hne
    intro he
    have him := congrArg Complex.im he
    simp [planeParameter, intervalArray] at him
    exact hne (hv (sub_eq_zero.mp him))
  · refine Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (sub_ne_zero.mpr ?_)
    intro he
    have him := congrArg Complex.im he
    simp [intervalShift, planeParameter, intervalArray] at him
    exact hP p hp (hv him)

/-- The original permutation sum on the plane at real displacement `a`. -/
def wallPermutationSum (x : D.Centre) (u : E) (a : ℝ) (W : Finset (Equiv.Perm (Fin b)))
    (term : Equiv.Perm (Fin b) → (Fin b → ℂ) → ℂ) (v : E) : ℂ :=
  ∑ j ∈ W, term j (D.planeParameter (x + a • (eD).symm u) v)

end HeightIntervalChart

namespace DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} {C : DatumGramContour F a d hd}
    {D : HeightIntervalChart b} {f : (Fin b → ℝ) → ℂ} {x : D.Centre}
    {u : IntervalCentreEuclideanSpace D.m D.d} {hu : ‖u‖ = 1} {l r : ℝ}
    {t : Fin D.k → ℤ} {P : Finset (Fin D.k × Fin D.k)} {U : Set (Fin b → ℂ)}
    {W : Finset (Equiv.Perm (Fin b))} {term : Equiv.Perm (Fin b) → (Fin b → ℂ) → ℂ}

theorem HasAlignedStripBounds.exists_wall_sum
    (h : C.HasAlignedStripBounds f x hu l r t P U W term)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (hD : D.MatchesRanks d)
    (hP : ∀ p ∈ P, p.1 ≠ p.2) (hU : IsOpen U)
    (hc : HasPermutationCancellation (D.alignedPairs t P 0) (D.alignedPairs t P 1) W term U) :
    ∃ g : (ℝ ∙ u)ᗮ → ℂ → ℂ, IsRegularIntervalStrip hu l r g ∧ ∀ a ∈ Icc l r,
      intervalCentreWallIntegrand hu
        (fun w ζ => g w ζ / D.alignedPoleProduct t P (D.lineParameter x u w ζ)) a =ᵐ[volume]
          D.wallPermutationSum x u a W term := by
  obtain ⟨G, _, _, hval, hreg⟩ := h.exists_regular hf hs hD hP hU hc
  obtain ⟨_, R, _, _, hR, _, hdisc⟩ := h
  refine ⟨fun w ζ => G (D.lineParameter x u w ζ), hreg, fun a ha => ?_⟩
  let x' := x + a • (intervalCentreEuclideanEquiv D.m D.d D.hm).symm u
  filter_upwards [D.ae_aligned_products_ne t P hP x'] with v hv
  let p := (unitLineCoordinates u hu).symm v
  let ζ : ℂ := a + p.2 * I
  have hζ : ζ.re ∈ Icc l r := by simpa [ζ] using ha
  have hmem : D.lineParameter x u p.1 ζ ∈ U := by
    simpa using (hdisc p.1 ζ hζ 0 (mem_closedBall_self (by positivity))).1
  have he : D.lineParameter x u p.1 ζ = D.planeParameter x' v := D.lineParameter_eq_planeParameter x hu a v
  have hden : D.alignedDenominator t P (D.lineParameter x u p.1 ζ) ≠ 0 := he.symm ▸ hv.1
  change G (D.lineParameter x u p.1 ζ) / D.alignedPoleProduct t P (D.lineParameter x u p.1 ζ) = _
  rw [hval _ hmem (D.restrictBlocks_lineParameter _ _ _ _) hden, he, mul_div_cancel_left₀ _ hv.2]
  rfl

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
