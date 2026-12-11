import Langlands.Representation.RealReductive.CartanImaginaryCharacterTransfer

/-! # The real and complex sign under changes of positive system -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Classical MeasureTheory Langlands.QuotientIntegration

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {Q Q' : Finset (𝔥 →ₗ[ℝ] ℂ)}

/-- The denominator factor of a root, expressed in terms of its character. -/
def cartanDenominatorFactor (h : R.cartanSubgroup 𝔥) (α : 𝔥 →ₗ[ℝ] ℂ) : ℂ :=
  1 - (R.cartanRootCharacter 𝔥 α h : ℂ)⁻¹

/-- The root factor of the denominator after absorbing the real-root sign. -/
def signedCartanDenominatorFactor (h : R.cartanSubgroup 𝔥) (α : 𝔥 →ₗ[ℝ] ℂ) : ℂ :=
  if R.IsRealCartanRoot 𝔥 α then (‖cartanDenominatorFactor h α‖ : ℂ)
  else cartanDenominatorFactor h α

private theorem cartanDenominatorFactor_ofReal_re (h𝔥 : R.IsThetaStableCartan 𝔥)
    (h : R.cartanSubgroup 𝔥) {α : 𝔥 →ₗ[ℝ] ℂ} (hα : R.IsRealCartanRoot 𝔥 α) :
    ((cartanDenominatorFactor h α).re : ℂ) = cartanDenominatorFactor h α := by
  have hi := cartanRootCharacter_im_eq_zero_of_real h𝔥 hα h
  exact Complex.ext (Complex.ofReal_re _) (by
    simp [cartanDenominatorFactor, Complex.inv_im, hi])

/-- Absorbing the real-root sign replaces each real denominator factor by its norm. -/
theorem realRootSign_mul_weylDenominator (h𝔥 : R.IsThetaStableCartan 𝔥)
    (x : R.rhoCover 𝔥 Q) :
    (R.realRootSign 𝔥 Q x.val.1 : ℂ) * R.weylDenominator 𝔥 Q x =
      (x.val.2 : ℂ) * ∏ α ∈ Q, signedCartanDenominatorFactor x.val.1 α := by
  let d := cartanDenominatorFactor x.val.1
  let s := Q.filter (R.IsRealCartanRoot 𝔥)
  let r := ∏ α ∈ s, d α
  have hr : (r.re : ℂ) = r := by
    have hprod : (↑(∏ α ∈ s, (d α).re) : ℂ) = r := by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun α hα =>
        cartanDenominatorFactor_ofReal_re h𝔥 x.val.1 (Finset.mem_filter.mp hα).2
    have hre := congrArg Complex.re hprod
    rw [Complex.ofReal_re] at hre
    rw [← hre]
    exact hprod
  have hs : ((R.realRootSign 𝔥 Q x.val.1 : ℝ) : ℂ) =
      (((SignType.sign r.re : SignType) : ℝ) : ℂ) := by
    simp only [realRootSign, r, s, d, cartanDenominatorFactor, Units.val_inv_eq_inv_val]
  have hnorm : (((SignType.sign r.re : SignType) : ℝ) : ℂ) * r = (‖r‖ : ℂ) := by
    have hn : ‖r‖ = |r.re| := (congrArg norm hr).symm.trans (Complex.norm_real _)
    calc
      _ = (((SignType.sign r.re : SignType) : ℝ) : ℂ) * (r.re : ℂ) :=
        congrArg (fun z => _ * z) hr.symm
      _ = _ := by rw [← Complex.ofReal_mul, sign_mul_self, hn]
  have hden : R.weylDenominator 𝔥 Q x = (x.val.2 : ℂ) * ∏ α ∈ Q, d α := by
    simp only [weylDenominator, d, cartanDenominatorFactor, Units.val_inv_eq_inv_val]
  rw [hden, hs]
  conv_lhs =>
    rw [← Finset.prod_filter_mul_prod_filter_not Q (R.IsRealCartanRoot 𝔥) d]
  rw [← Finset.prod_filter_mul_prod_filter_not Q (R.IsRealCartanRoot 𝔥)
    (signedCartanDenominatorFactor x.val.1)]
  have hreal : (∏ α ∈ s, signedCartanDenominatorFactor x.val.1 α) = (‖r‖ : ℂ) := by
    rw [show r = ∏ α ∈ s, d α by rfl, norm_prod, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun α hα =>
      ite_eq_left (Finset.mem_filter.mp hα).2
  have hother : (∏ α ∈ Q.filter (fun α => ¬ R.IsRealCartanRoot 𝔥 α),
      signedCartanDenominatorFactor x.val.1 α) =
      ∏ α ∈ Q.filter (fun α => ¬ R.IsRealCartanRoot 𝔥 α), d α :=
    Finset.prod_congr rfl fun α hα => ite_eq_right (Finset.mem_filter.mp hα).2
  change (((SignType.sign r.re : SignType) : ℝ) : ℂ) *
    ((x.val.2 : ℂ) * (r * _)) = (x.val.2 : ℂ) * (_ * _)
  rw [hreal, hother, ← hnorm]
  ac_rfl

theorem IsCartanPositiveSystem.neg_mem_sdiff (hQ : R.IsCartanPositiveSystem 𝔥 Q)
    (hQ' : R.IsCartanPositiveSystem 𝔥 Q') {α : 𝔥 →ₗ[ℝ] ℂ} (hα : α ∈ Q' \ Q) :
    -α ∈ Q \ Q' := by
  obtain ⟨hα', hα₀⟩ := Finset.mem_sdiff.mp hα
  exact Finset.mem_sdiff.mpr
    ⟨(hQ.neg_mem_iff (hQ'.isCartanRoot hα')).mpr hα₀, hQ'.2.1 α hα'⟩

private theorem flip_signedCartanDenominatorFactor (h𝔥 : R.IsThetaStableCartan 𝔥)
    (h : R.cartanSubgroup 𝔥) {α : 𝔥 →ₗ[ℝ] ℂ}
    (hα : R.IsCartanRoot 𝔥 α) (hα' : R.IsCartanRoot 𝔥 (-α)) :
    (R.cartanRootCharacter 𝔥 α h : ℂ) * signedCartanDenominatorFactor h α =
      (if R.IsRealCartanRoot 𝔥 α then
        (((SignType.sign (R.cartanRootCharacter 𝔥 α h : ℂ).re : SignType) : ℝ) : ℂ)
      else -1) * signedCartanDenominatorFactor h (-α) := by
  let c : ℂ := R.cartanRootCharacter 𝔥 α h
  have hc : c ≠ 0 := Units.ne_zero _
  have hd : c * cartanDenominatorFactor h α = -cartanDenominatorFactor h (-α) := by
    rw [cartanDenominatorFactor, cartanDenominatorFactor,
      cartanRootCharacter_neg (daggerLie_mem_of_isThetaStableCartan h𝔥), Units.val_inv_eq_inv_val,
      inv_inv]
    change c * (1 - c⁻¹) = -(1 - c)
    rw [mul_sub, mul_one, mul_inv_cancel₀ hc]
    ring
  have hr : R.IsRealCartanRoot 𝔥 (-α) ↔ R.IsRealCartanRoot 𝔥 α := by
    simp only [IsRealCartanRoot, hα, hα', true_and, LinearMap.neg_apply, Complex.neg_im,
      neg_eq_zero]
  by_cases hReal : R.IsRealCartanRoot 𝔥 α
  · simp only [signedCartanDenominatorFactor, hr, hReal, ite_true]
    have hh := congrArg norm hd
    simp only [norm_mul, norm_neg] at hh
    have hcR : (c.re : ℂ) = c :=
      Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans
        (cartanRootCharacter_im_eq_zero_of_real h𝔥 hReal h).symm)
    have hn : ‖c‖ = |c.re| := (congrArg norm hcR).symm.trans (Complex.norm_real _)
    have hs : (↑((SignType.sign c.re : SignType) : ℝ) : ℂ) * ↑‖c‖ = c := by
      rw [hn, ← Complex.ofReal_mul, sign_mul_abs, hcR]
    change c * ↑‖cartanDenominatorFactor h α‖ =
      (↑((SignType.sign c.re : SignType) : ℝ) : ℂ) * ↑‖cartanDenominatorFactor h (-α)‖
    rw [← hh, Complex.ofReal_mul, ← mul_assoc, hs]
  · simp only [signedCartanDenominatorFactor, hr, hReal, ite_false, neg_one_mul]
    exact hd

private theorem realComplexSign_eq_prod (hI : Q'.filter (R.IsImaginaryCartanRoot 𝔥) =
    Q.filter (R.IsImaginaryCartanRoot 𝔥)) (h : R.cartanSubgroup 𝔥) :
    R.realComplexSign 𝔥 Q Q' h =
      ∏ α ∈ Q' \ Q, if R.IsRealCartanRoot 𝔥 α then
        (((SignType.sign (R.cartanRootCharacter 𝔥 α h : ℂ).re : SignType) : ℝ) : ℂ) else -1 := by
  have hf : (Q' \ Q).filter (fun α => ¬ R.IsRealCartanRoot 𝔥 α ∧
      ¬ R.IsImaginaryCartanRoot 𝔥 α) = (Q' \ Q).filter (fun α => ¬ R.IsRealCartanRoot 𝔥 α) := by
    ext α
    simp only [Finset.mem_filter]
    refine ⟨fun hα => ⟨hα.1, hα.2.1⟩, fun hα => ⟨hα.1, hα.2, fun him => ?_⟩⟩
    have hm : α ∈ Q'.filter (R.IsImaginaryCartanRoot 𝔥) :=
      Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hα.1).1, him⟩
    rw [hI] at hm
    exact (Finset.mem_sdiff.mp hα.1).2 (Finset.mem_filter.mp hm).1
  rw [realComplexSign, hf, Finset.prod_ite, Finset.prod_const, mul_comm]

/-- If the imaginary positive roots agree, changing the positive system multiplies the
invariant integral by the real and complex sign. -/
theorem invariantIntegral_transfer_of_imaginary_eq (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hQ : R.IsCartanPositiveSystem 𝔥 Q) (hQ' : R.IsCartanPositiveSystem 𝔥 Q')
    (hI : Q'.filter (R.IsImaginaryCartanRoot 𝔥) = Q.filter (R.IsImaginaryCartanRoot 𝔥))
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))) (f : R.zeroGroup → ℂ)
    (x : R.rhoCover 𝔥 Q) (x' : R.rhoCover 𝔥 Q')
    (hx : x'.val = R.rhoCoverTransfer 𝔥 Q Q' x) :
    R.invariantIntegral 𝔥 Q' ν f x' = R.realComplexSign 𝔥 Q Q' x.val.1 *
      R.invariantIntegral 𝔥 Q ν f x := by
  let h := x.val.1
  let d := signedCartanDenominatorFactor h
  let c (α : 𝔥 →ₗ[ℝ] ℂ) : ℂ := R.cartanRootCharacter 𝔥 α h
  let ε (α : 𝔥 →ₗ[ℝ] ℂ) : ℂ := if R.IsRealCartanRoot 𝔥 α then
    (((SignType.sign (c α).re : SignType) : ℝ) : ℂ) else -1
  have hBase : x'.val.1 = h := by
    change x'.val.1 = (R.rhoCoverTransfer 𝔥 Q Q' x).1
    exact congrArg Prod.fst hx
  have hSecond : (x'.val.2 : ℂ) = (x.val.2 : ℂ) * ∏ α ∈ Q' \ Q, c α := by
    have hz := congrArg (fun p : R.cartanSubgroup 𝔥 × ℂˣ => (p.2 : ℂ)) hx
    simpa only [rhoCoverTransfer, Units.val_mul, Units.coe_prod] using hz
  have hFlip : (∏ α ∈ Q' \ Q, c α * d α) =
      (∏ α ∈ Q' \ Q, ε α) * ∏ α ∈ Q \ Q', d α := by
    have hprod : (∏ α ∈ Q' \ Q, d (-α)) = ∏ α ∈ Q \ Q', d α :=
      Finset.prod_nbij' (fun α => -α) (fun α => -α)
        (fun _ => hQ.neg_mem_sdiff hQ') (fun _ => hQ'.neg_mem_sdiff hQ)
        (fun α _ => neg_neg α) (fun α _ => neg_neg α) (fun _ _ => rfl)
    rw [← hprod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun α hα => flip_signedCartanDenominatorFactor h𝔥 h
      (hQ'.isCartanRoot (Finset.mem_sdiff.mp hα).1)
      (hQ.isCartanRoot (Finset.mem_sdiff.mp (hQ.neg_mem_sdiff hQ' hα)).1)
  have hDen : (∏ α ∈ Q' \ Q, c α) * (∏ α ∈ Q', d α) =
      (∏ α ∈ Q' \ Q, ε α) * (∏ α ∈ Q, d α) := by
    rw [← Finset.prod_inter_mul_prod_sdiff Q' Q d, Finset.inter_comm Q' Q,
      ← Finset.prod_inter_mul_prod_sdiff Q Q' d]
    calc
      _ = (∏ α ∈ Q ∩ Q', d α) * ∏ α ∈ Q' \ Q, c α * d α := by
        rw [Finset.prod_mul_distrib]
        ac_rfl
      _ = _ := by rw [hFlip]; ac_rfl
  unfold invariantIntegral
  rw [realRootSign_mul_weylDenominator h𝔥 x', realRootSign_mul_weylDenominator h𝔥 x,
    hBase, hSecond, realComplexSign_eq_prod hI]
  change ((x.val.2 : ℂ) * (∏ α ∈ Q' \ Q, c α) * (∏ α ∈ Q', d α)) * _ =
    (∏ α ∈ Q' \ Q, ε α) * (((x.val.2 : ℂ) * ∏ α ∈ Q, d α) * _)
  rw [mul_assoc (x.val.2 : ℂ), hDen]
  ac_rfl

end Langlands.RealReductive.RealReductiveGroup
