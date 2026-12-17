import Langlands.Endoscopy.Weighted.TwistedWeightLimit
import Langlands.LinearAlgebra.GMFamilyOrthogonalSetBounds
import Langlands.LinearAlgebra.GMFamilySmoothExtension

/-! # The regular limit of the twisted weight and its invariance under common shifts -/

noncomputable section

open Filter Langlands.GMFamily
open scoped Topology RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

/-- The parameters off every root wall of `a` are dense in `StrongDual ℝ a`. -/
theorem dense_offWalls : Dense {Λ : StrongDual ℝ a | OffWalls R a Λ} := by
  classical
  let l (α : E) : StrongDual ℝ a →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (restrictedRoot a α)
  have hn : ∀ α ∈ R.filter (fun α => restrictedRoot a α ≠ 0), l α ≠ 0 := by
    intro α hα hz
    have hne := (Finset.mem_filter.mp hα).2
    have h0 : l α (innerSL ℝ (restrictedRoot a α)) = 0 := by
      rw [hz]; rfl
    change innerSL ℝ (restrictedRoot a α) (restrictedRoot a α) = 0 at h0
    rw [innerSL_apply_apply] at h0
    exact hne (inner_self_eq_zero.mp h0)
  have h := dense_nonzero_forms (V := StrongDual ℝ a) (R.filter fun α => restrictedRoot a α ≠ 0) l hn
  refine h.mono fun Λ hΛ α hα hne => ?_
  exact hΛ α (Finset.mem_filter.mpr ⟨hα, hne⟩)

/-- The regular set of the weight is dense: off the walls every chamber denominator is
nonzero. -/
theorem dense_weightRegular (hR : IsRootSet R) (ha : IsLeviSpace R a) :
    Dense (weightRegular R a) :=
  dense_offWalls.mono fun _ hΛ _ hS => theta_ne_zero_of_offWalls hR ha subset_rfl hS hΛ

omit [FiniteDimensional ℝ E] in
/-- The height family of `H` is the exponential family `e^{λ(Y_P)}` of `Y = -H`. -/
theorem heightFamily_eq_exp_neg (H : Finset E → a) :
    heightFamily a H = fun S Λ => Complex.exp (Complex.I * (Λ ((-H) S) : ℂ)) := by
  funext S Λ
  simp only [heightFamily, Pi.neg_apply, map_neg, Complex.ofReal_neg, mul_neg]

/-- If the negatives of the heights form a positive orthogonal set, the height family is a
`(G, M)`-family. -/
theorem isFamily_heightFamily {H : Finset E → a} (hH : IsPositiveOrthogonalSet R a (-H)) :
    IsFamily R a (heightFamily a H) := by
  rw [heightFamily_eq_exp_neg]
  exact isFamily_exp_of_orthogonal hH

/-- A `(G, M)`-family sum has a limit at zero through the regular set: the value at zero of
its smooth extension. -/
theorem exists_tendsto_cM (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {c : Finset E → StrongDual ℝ a → ℂ} (hc : IsFamily R a c) :
    ∃ L : ℂ, Tendsto (cM R a c) (𝓝[weightRegular R a] 0) (𝓝 L) := by
  obtain ⟨f, hf, hfc⟩ := smoothExtension R a hR ha c hc
  refine ⟨f 0, ((hf.continuous.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with Λ hΛ
  exact hfc Λ hΛ

/-- A common shift `z` of the heights on all chambers multiplies the family sum by
`e^{-iΛ(z)}`. -/
theorem cM_heightFamily_shift {H H' : Finset E → a} {z : a}
    (hH' : ∀ P ∈ parabolics R a, H' P = z + H P) (Λ : StrongDual ℝ a) :
    cM R a (heightFamily a H') Λ =
      Complex.exp (-(Complex.I * (Λ z : ℂ))) * cM R a (heightFamily a H) Λ := by
  unfold cM
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [heightFamily, heightFamily, hH' S hS, map_add, Complex.ofReal_add, mul_add, neg_add,
    Complex.exp_add, mul_assoc]

omit [FiniteDimensional ℝ E] in
private theorem tendsto_exp_shift (z : a) :
    Tendsto (fun Λ : StrongDual ℝ a => Complex.exp (-(Complex.I * (Λ z : ℂ))))
      (𝓝 0) (𝓝 1) := by
  have hc : Continuous fun Λ : StrongDual ℝ a => Complex.exp (-(Complex.I * (Λ z : ℂ))) :=
    Complex.continuous_exp.comp ((continuous_const.mul
      (Complex.continuous_ofReal.comp (ContinuousLinearMap.apply ℝ ℝ z).continuous)).neg)
  simpa using hc.tendsto 0

/-- **Regular limit and common shifts of the twisted weight.** -/
theorem twistedWeightLimit : TwistedWeightLimitStatement.{u} := by
  intro E _ _ _ R a hR ha
  have hdense : Dense (weightRegular R a) := dense_weightRegular hR ha
  have : (𝓝[weightRegular R a] (0 : StrongDual ℝ a)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (hdense 0)
  refine ⟨hdense, fun H hH => ?_⟩
  have hfam : IsFamily R a (heightFamily a H) := isFamily_heightFamily hH
  obtain ⟨L, hL⟩ := exists_tendsto_cM hR ha hfam
  have hw : twistedWeight R a H = L := hL.limUnder_eq
  have hlim : Tendsto (cM R a (heightFamily a H)) (𝓝[weightRegular R a] 0)
      (𝓝 (twistedWeight R a H)) := hw ▸ hL
  refine ⟨hfam, hlim, fun f hf heq => ?_, fun H' z hH' => ?_⟩
  · exact tendsto_nhds_unique hlim
      ((hf.tendsto.mono_left nhdsWithin_le_nhds).congr' (eventuallyEq_nhdsWithin_of_eqOn heq))
  · have h1 : Tendsto (cM R a (heightFamily a H')) (𝓝[weightRegular R a] 0)
        (𝓝 (1 * twistedWeight R a H)) := by
      refine (((tendsto_exp_shift z).mono_left nhdsWithin_le_nhds).mul hlim).congr ?_
      intro Λ
      exact (cM_heightFamily_shift hH' Λ).symm
    rw [one_mul] at h1
    exact h1.limUnder_eq

end Langlands.Endoscopy.Weighted
