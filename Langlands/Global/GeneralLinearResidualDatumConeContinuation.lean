import Langlands.Global.GeneralLinearResidualDatumInversionCone
import Langlands.Global.GeneralLinearResidualDatumInversionContinuation

/-! # Simultaneous choice of inversion numerators with individual domains -/
noncomputable section
open Langlands.Analysis Set NumberField
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace Langlands.Global.GeneralLinearResidual.DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} {α : Type*}
    {C : DatumGramContour F a d hd} {hc : C.HasCorootChart} {hb : 0 < b}
    {φ : AdelicGL F (a + 1) → ℂ} {L : Fin b → α}
local notation "Z" => (Fin b → ℂ)

/-- Uniform polynomial bounds over a finite family, allowing each function
its own domain. -/
theorem exists_common_polynomial_bound {ι : Type*} [Finite ι] {R : ι → Z → ℂ} {U : ι → Set Z}
    (H : ∀ i, ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ s ∈ U i, ‖R i s‖ ≤ A * (1 + ‖s‖) ^ N) :
    ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ i, ∀ s ∈ U i, ‖R i s‖ ≤ A * (1 + ‖s‖) ^ N := by
  choose B n hB hn using H
  obtain ⟨D, hD⟩ := (finite_range B).bddAbove
  obtain ⟨N, hN⟩ := (finite_range n).bddAbove
  refine ⟨max D 0, N, le_max_right _ _, fun i s hs => (hn i s hs).trans ?_⟩
  exact mul_le_mul ((hD (mem_range_self i)).trans (le_max_left _ _))
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg s)) (hN (mem_range_self i)))
    (by positivity) (le_max_right _ _)

/-- The numerator of each Weyl term satisfies estimates on its own cone. -/
def HasConeBounds (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)
    (R : Fin C.l → Z → ℂ) : Prop :=
  ∀ i, RegularOnInversionCone (C.weylSlot hc i) (R i)

variable {R : Fin C.l → (Fin b → ℂ) → ℂ}

theorem HasConeBounds.numerator (H : C.HasConeBounds hc R) (L : Fin b → α) :
    C.IsInversionNumerator hc (fun i s => R i s /
      coordinateDifferenceProduct (dominantInversions L (C.weylSlot hc i)) 1 s) L R := by
  let U := ⋂ i, {s | AnalyticAt ℂ (R i) s}
  constructor
  · refine ⟨U, isOpen_iInter_of_finite fun i => isOpen_analyticAt ℂ (R i),
      fun s hs => mem_iInter.mpr fun i => (H i).1 s (inInversionCone_of_antitone _ hs),
      fun i => ⟨?_, fun s _ hn => (mul_div_cancel₀ _ hn).symm⟩⟩
    intro s hs
    have hR : AnalyticAt ℂ (R i) s := mem_iInter.mp hs i
    exact hR.differentiableAt.differentiableWithinAt
  · intro T
    let V := {s : Z | Antitone (fun i => (s i).re) ∧ ∀ i, |(s i).re| ≤ T}
    obtain ⟨A, N, ha, h⟩ := exists_common_polynomial_bound (R := R) (U := fun _ => V) (fun i => by
      obtain ⟨D, n, hD, hn⟩ := (H i).2 T
      exact ⟨D, n, hD, fun s hs => hn s (inInversionCone_of_antitone _ hs.1) hs.2⟩)
    exact ⟨A, N, ha, fun s hs ht i => h i s ⟨hs, ht⟩⟩

/-- Agreement on separated initial planes can be obtained with all the
numerators regular on their respective inversion cones simultaneously. -/
theorem HasInitialInversionProducts.continueOnCones (H : C.HasInitialInversionProducts hc hb φ L) :
    ∃ g R, C.IsInversionContinuation hc hb φ L g R ∧ C.HasConeBounds hc R := by
  choose f hf A hA using H
  obtain ⟨B, hB⟩ := (finite_range A).bddAbove
  choose R hR hfar using fun i => admitsConeClearing_of_mem_inversionProductSpan (hf i)
  choose a₀ h₀ using hfar
  obtain ⟨D, hD⟩ := (finite_range a₀).bddAbove
  have hcone : C.HasConeBounds hc R := hR
  refine ⟨_, R, ⟨hcone.numerator L, max B (max D 1), fun x hx i v => ?_⟩, hcone⟩
  let s := (datumSingletonChart d hb).planeParameter x v
  have hgap (j k : Fin b) (hjk : j < k) : max D 1 < (s j).re - (s k).re := by
    unfold s
    rw [singleton_re, singleton_re]
    exact (le_max_right _ _).trans_lt (hx j k hjk)
  let P := coordinateDifferenceProduct (dominantInversions L (C.weylSlot hc i)) 1
  have hn : P s ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp => sub_ne_zero.mpr ?_
    have hlt := (mem_dominantPairs.mp (dominantInversions_subset _ _ hp)).1
    have h1 := (le_max_right D 1).trans_lt (hgap _ _ hlt)
    intro heq
    rw [← Complex.sub_re, heq, Complex.one_re] at h1
    exact lt_irrefl _ h1
  refine Eq.trans (b := f i s) ?_ (hA i x (fun j k hjk => (hB (mem_range_self i)).trans_lt
    ((le_max_left _ _).trans_lt (hx j k hjk))) v)
  change R i s / P s = f i s
  rw [h₀ i s (fun j k hjk => (hD (mem_range_self i)).trans_lt
    ((le_max_left D 1).trans_lt (hgap j k hjk)))]
  exact mul_div_cancel_left₀ _ hn

end Langlands.Global.GeneralLinearResidual.DatumGramContour
