import Langlands.Global.GeneralLinearResidualDatumGapClearing

/-! # Simultaneous continuation from inversion products -/
noncomputable section
open Langlands.Analysis MeasureTheory Set NumberField
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Langlands.Global.GeneralLinearResidual.DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} {α : Type*}
    (C : DatumGramContour F a d hd) (hc : C.HasCorootChart) (hb : 0 < b)
    (φ : AdelicGL F (a + 1) → ℂ) (L : Fin b → α)
local notation "Z" => (Fin b → ℂ)

/-- At large ordered gaps the coefficient of each permutation is a finite
linear combination of products over its inversions. Only the values on the
initial singleton planes are prescribed. -/
def HasInitialInversionProducts : Prop :=
  ∀ i : Fin C.l, ∃ f ∈ inversionProductSpan L (C.weylSlot hc i), ∃ A : ℝ,
    ∀ x : DatumCentreSpace d, (∀ j k, j < k → A < x.val j - x.val k) → ∀ v,
      f ((datumSingletonChart d hb).planeParameter x v) = C.initialPlaneCoefficient φ x i v

/-- A cleared family on the ordered chamber with one threshold for
agreement with all the initial coefficients. -/
def IsInversionContinuation (g R : Fin C.l → Z → ℂ) : Prop :=
  C.IsInversionNumerator hc g L R ∧ ∃ A : ℝ,
    ∀ x : DatumCentreSpace d, (∀ j k, j < k → A < x.val j - x.val k) → ∀ i v,
      g i ((datumSingletonChart d hb).planeParameter x v) = C.initialPlaneCoefficient φ x i v

variable {C hc hb φ L}

theorem exists_inversionNumerator_of_gapClearing {f : Fin C.l → Z → ℂ}
    (h : ∀ i, AdmitsGapClearing
      (coordinateDifferenceProduct (dominantInversions L (C.weylSlot hc i)) 1) (f i)) :
    ∃ (g R : Fin C.l → Z → ℂ) (A : ℝ), C.IsInversionNumerator hc g L R ∧
      ∀ s : Z, (∀ j k, j < k → A < (s j).re - (s k).re) → ∀ i, g i s = f i s := by
  choose R ha hg he using h
  choose a₀ h₀ using he
  obtain ⟨A, hA⟩ := (finite_range a₀).bddAbove
  let P := fun i => coordinateDifferenceProduct (dominantInversions L (C.weylSlot hc i)) 1
  let U := ⋂ i, {s | AnalyticAt ℂ (R i) s}
  refine ⟨fun i s => R i s / P i s, R, max A 1, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨U, isOpen_iInter_of_finite fun i => isOpen_analyticAt ℂ (R i),
      fun s hs => mem_iInter.mpr fun i => ha i s hs, fun i => ⟨?_, ?_⟩⟩
    · intro s hs
      have hR : AnalyticAt ℂ (R i) s := mem_iInter.mp hs i
      exact hR.differentiableAt.differentiableWithinAt
    · intro s _ hn
      exact (mul_div_cancel₀ _ hn).symm
  · intro T
    choose B n hB hn using fun i => hg i T
    obtain ⟨D, hD⟩ := (finite_range B).bddAbove
    obtain ⟨N, hN⟩ := (finite_range n).bddAbove
    refine ⟨max D 0, N, le_max_right _ _, fun s hs ht i => (hn i s hs ht).trans ?_⟩
    exact mul_le_mul ((hD (mem_range_self i)).trans (le_max_left _ _))
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg s)) (hN (mem_range_self i)))
      (by positivity) (le_max_right _ _)
  · intro s hs i
    have hn : P i s ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp => sub_ne_zero.mpr ?_
      have hlt := (mem_dominantPairs.mp (dominantInversions_subset _ _ hp)).1
      have h1 := (le_max_right A 1).trans_lt (hs _ _ hlt)
      intro heq
      rw [← Complex.sub_re, heq, Complex.one_re] at h1
      exact lt_irrefl _ h1
    change R i s / P i s = f i s
    rw [h₀ i s (fun j k hjk => (hA (mem_range_self i)).trans_lt
      ((le_max_left A 1).trans_lt (hs j k hjk)))]
    exact mul_div_cancel_left₀ _ hn

/-- The product expansion provides a common analytic domain and common
polynomial estimates for all the inversion numerators. -/
theorem HasInitialInversionProducts.continue (H : C.HasInitialInversionProducts hc hb φ L) :
    ∃ g R, C.IsInversionContinuation hc hb φ L g R := by
  choose f hf A hA using H
  obtain ⟨B, hB⟩ := (finite_range A).bddAbove
  obtain ⟨g, R, T, hR, he⟩ := exists_inversionNumerator_of_gapClearing
    (C := C) (hc := hc) (L := L) (f := f) fun i => admitsGapClearing_of_mem_inversionProductSpan (hf i)
  refine ⟨g, R, hR, max T B, fun x hx i v => ?_⟩
  refine (he _ ?_ i).trans (hA i x (fun j k hjk => (hB (mem_range_self i)).trans_lt
    ((le_max_right T B).trans_lt (hx j k hjk))) v)
  intro j k hjk
  rw [singleton_re, singleton_re]
  exact (le_max_left T B).trans_lt (hx j k hjk)

end Langlands.Global.GeneralLinearResidual.DatumGramContour
