import Langlands.Representation.RealReductive.CartanInvariantIntegralChange

/-! # The Weyl denominator on the imaginary-root cover -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Classical

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P Q : Finset (𝔥 →ₗ[ℝ] ℂ)}

local notation "imaginary" => R.IsImaginaryCartanRoot 𝔥

private theorem neg_mem_sdiff_imaginary (hP : R.IsCartanPositiveSystem 𝔥 P)
    (hQ : R.IsCartanPositiveSystem 𝔥 Q) {α : 𝔥 →ₗ[ℝ] ℂ}
    (hα : α ∈ Q.filter imaginary \ P.filter imaginary) :
    -α ∈ P.filter imaginary \ Q.filter imaginary := by
  obtain ⟨hαQ, hαP⟩ := Finset.mem_sdiff.mp hα
  obtain ⟨hαQ, him⟩ := Finset.mem_filter.mp hαQ
  have hαPQ : α ∈ Q \ P :=
    Finset.mem_sdiff.mpr ⟨hαQ, fun h => hαP (Finset.mem_filter.mpr ⟨h, him⟩)⟩
  obtain ⟨hnegP, hnegQ⟩ := Finset.mem_sdiff.mp (hP.neg_mem_sdiff hQ hαPQ)
  exact Finset.mem_sdiff.mpr
    ⟨Finset.mem_filter.mpr ⟨hnegP, (hQ.isImaginaryCartanRoot_neg_iff hαQ).mpr him⟩,
      fun h => hnegQ (Finset.mem_filter.mp h).1⟩

private theorem prod_neg_sdiff {M : Type*} [CommMonoid M]
    (forward : ∀ α ∈ Q \ P, -α ∈ P \ Q) (backward : ∀ α ∈ P \ Q, -α ∈ Q \ P)
    (f : (𝔥 →ₗ[ℝ] ℂ) → M) :
    (∏ α ∈ Q \ P, f (-α)) = ∏ α ∈ P \ Q, f α :=
  Finset.prod_nbij' (fun α => -α) (fun α => -α) forward backward
    (fun α _ => neg_neg α) (fun α _ => neg_neg α) (fun _ _ => rfl)

variable (hI : R.IsInnerType) (h𝔥 : R.IsThetaStableCartan 𝔥)
  (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup))

theorem image_filter_imaginary_normalizerTransport (P : Finset (𝔥 →ₗ[ℝ] ℂ)) :
    (P.filter imaginary).image (R.normalizerTransport hI h𝔥 n) =
      (P.image (R.normalizerTransport hI h𝔥 n)).filter imaginary := by
  rw [Finset.filter_image]
  simp only [normalizerTransport, isImaginaryCartanRoot_transport_iff]

private theorem weylConjHom_mem_rhoCover_imaginary (hP : R.IsCartanPositiveSystem 𝔥 P)
    {x : R.cartanSubgroup 𝔥 × ℂˣ} (hx : x ∈ R.rhoCover 𝔥 (P.filter imaginary)) :
    R.weylConjHom 𝔥 n (P.filter imaginary)
      ((P.filter imaginary).image (R.normalizerTransport hI h𝔥 n)) x ∈
        R.rhoCover 𝔥 (P.filter imaginary) := by
  let P' := P.image (R.normalizerTransport hI h𝔥 n)
  let I := P.filter imaginary
  let I' := P'.filter imaginary
  let c (α : 𝔥 →ₗ[ℝ] ℂ) := R.cartanRootCharacter 𝔥 α x.1
  have hP' : R.IsCartanPositiveSystem 𝔥 P' :=
    isCartanPositiveSystem_image_normalizerTransport hI h𝔥 hP n
  have hprod : (∏ α ∈ I \ I', c α) = (∏ α ∈ I' \ I, c α)⁻¹ := by
    rw [← prod_neg_sdiff (fun _ => neg_mem_sdiff_imaginary hP hP')
      (fun _ => neg_mem_sdiff_imaginary hP' hP) c,
      ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun α _ => cartanRootCharacter_neg
      (daggerLie_mem_of_isThetaStableCartan h𝔥) α x.1
  have hsq : (∏ α ∈ I, c α) * (∏ α ∈ I' \ I, c α) ^ 2 = ∏ α ∈ I', c α := by
    rw [← Finset.prod_inter_mul_prod_sdiff I I' c, ← Finset.prod_inter_mul_prod_sdiff I' I c,
      hprod, Finset.inter_comm I I']
    group
  rw [mem_rhoCover] at hx ⊢
  rw [weylConjHom_apply, mul_pow, hx, rhoSquareCharacter_apply, rhoSquareCharacter_apply,
    rhoShiftCharacter_apply, image_filter_imaginary_normalizerTransport, hsq]
  change (∏ α ∈ P'.filter imaginary, c α) =
    ∏ α ∈ I, R.cartanRootCharacter 𝔥 α (R.cartanConj 𝔥 n x.1)
  rw [show P' = P.image (R.normalizerTransport hI h𝔥 n) by rfl,
    ← image_filter_imaginary_normalizerTransport,
    Finset.prod_image (fun _ _ _ _ e => normalizerTransport_injective hI h𝔥 n e)]
  exact Finset.prod_congr rfl fun α _ => cartanRootCharacter_normalizerTransport hI h𝔥 n α x.1

/-- The normalizer acts on the ρ-cover formed using the positive imaginary roots. -/
def imaginaryRhoCoverWeylHom (hP : R.IsCartanPositiveSystem 𝔥 P) :
    R.rhoCover 𝔥 (P.filter imaginary) →* R.rhoCover 𝔥 (P.filter imaginary) :=
  ((R.weylConjHom 𝔥 n (P.filter imaginary)
      ((P.filter imaginary).image (R.normalizerTransport hI h𝔥 n))).comp
        (R.rhoCover 𝔥 (P.filter imaginary)).subtype).codRestrict _
          fun x => weylConjHom_mem_rhoCover_imaginary hI h𝔥 n hP x.2

@[simp] theorem coe_imaginaryRhoCoverWeylHom (hP : R.IsCartanPositiveSystem 𝔥 P)
    (x : R.rhoCover 𝔥 (P.filter imaginary)) :
    (imaginaryRhoCoverWeylHom hI h𝔥 n hP x).val =
      R.weylConjHom 𝔥 n (P.filter imaginary)
        ((P.filter imaginary).image (R.normalizerTransport hI h𝔥 n)) x :=
  rfl

/-- The imaginary Weyl translate is composition with the lift of Cartan conjugation. -/
theorem rhoCoverWeylTranslate_imaginary_eq (hP : R.IsCartanPositiveSystem 𝔥 P)
    (hQ : R.IsConjugatePositiveSystem 𝔥 (n : R.zeroGroup) (P.filter imaginary) Q)
    (F : R.rhoCover 𝔥 (P.filter imaginary) → ℂ) (x : R.rhoCover 𝔥 (P.filter imaginary)) :
    R.rhoCoverWeylTranslate 𝔥 (n : R.zeroGroup) (P.filter imaginary) Q F x =
      F (imaginaryRhoCoverWeylHom hI h𝔥 n hP x) := by
  rw [isConjugatePositiveSystem_iff_eq_image_normalizerTransport hI h𝔥] at hQ
  subst Q
  let y := imaginaryRhoCoverWeylHom hI h𝔥 n hP x
  have hy : ((y.val.1 : R.zeroGroup), (y.val.2 : ℂ)) =
      ((n : R.zeroGroup)⁻¹ * (x.val.1 : R.zeroGroup) * n,
        ((R.rhoCoverTransfer 𝔥 (P.filter imaginary)
          ((P.filter imaginary).image (R.normalizerTransport hI h𝔥 n)) x).2 : ℂ)) := by
    change ( ((imaginaryRhoCoverWeylHom hI h𝔥 n hP x).val.1 : R.zeroGroup),
      ((imaginaryRhoCoverWeylHom hI h𝔥 n hP x).val.2 : ℂ)) = _
    rw [coe_imaginaryRhoCoverWeylHom, weylConjHom_apply, rhoShiftCharacter_apply]
    rfl
  unfold rhoCoverWeylTranslate rhoCoverExtend
  split_ifs with hex
  · exact congrArg F (rhoCover_ext (congrArg Prod.fst (hex.choose_spec.trans hy.symm))
      (congrArg Prod.snd (hex.choose_spec.trans hy.symm)))
  · exact absurd ⟨y, hy⟩ hex

private theorem weylDenominator_weylConj
    (forward : ∀ α ∈ P.image (R.normalizerTransport hI h𝔥 n) \ P,
      -α ∈ P \ P.image (R.normalizerTransport hI h𝔥 n))
    (backward : ∀ α ∈ P \ P.image (R.normalizerTransport hI h𝔥 n),
      -α ∈ P.image (R.normalizerTransport hI h𝔥 n) \ P)
    (x y : R.rhoCover 𝔥 P)
    (hy : y.val = R.weylConjHom 𝔥 n P (P.image (R.normalizerTransport hI h𝔥 n)) x) :
    R.weylDenominator 𝔥 P y =
      (-1) ^ (P.image (R.normalizerTransport hI h𝔥 n) \ P).card * R.weylDenominator 𝔥 P x := by
  let Q := P.image (R.normalizerTransport hI h𝔥 n)
  let c (α : 𝔥 →ₗ[ℝ] ℂ) : ℂ := R.cartanRootCharacter 𝔥 α x.val.1
  let d := cartanDenominatorFactor x.val.1
  have hy₁ : y.val.1 = R.cartanConj 𝔥 n x.val.1 := congrArg Prod.fst hy
  have hy₂ : (y.val.2 : ℂ) = (x.val.2 : ℂ) * ∏ α ∈ Q \ P, c α := by
    simpa only [weylConjHom_apply, rhoShiftCharacter_apply, Units.val_mul, Units.coe_prod]
      using congrArg (fun z : R.cartanSubgroup 𝔥 × ℂˣ => (z.2 : ℂ)) hy
  have hprod : (∏ α ∈ P, cartanDenominatorFactor y.val.1 α) = ∏ α ∈ Q, d α := by
    rw [Finset.prod_image (fun _ _ _ _ e => normalizerTransport_injective hI h𝔥 n e)]
    exact Finset.prod_congr rfl fun α _ => by
      simp only [d, cartanDenominatorFactor, hy₁, cartanRootCharacter_normalizerTransport]
  have hflip : (∏ α ∈ Q \ P, c α * d α) = (-1) ^ (Q \ P).card * ∏ α ∈ P \ Q, d α := by
    rw [← prod_neg_sdiff forward backward d, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun α _ => ?_
    simp only [d, cartanDenominatorFactor,
      cartanRootCharacter_neg (daggerLie_mem_of_isThetaStableCartan h𝔥), Units.val_inv_eq_inv_val,
      inv_inv, neg_one_mul]
    change c α * (1 - (c α)⁻¹) = -(1 - c α)
    rw [mul_sub, mul_one, mul_inv_cancel₀ (Units.ne_zero _)]
    ring
  have hbalance : (∏ α ∈ Q \ P, c α) * (∏ α ∈ Q, d α) =
      (-1) ^ (Q \ P).card * ∏ α ∈ P, d α := by
    rw [← Finset.prod_inter_mul_prod_sdiff Q P d, Finset.inter_comm Q P,
      ← Finset.prod_inter_mul_prod_sdiff P Q d]
    calc
      _ = (∏ α ∈ P ∩ Q, d α) * ∏ α ∈ Q \ P, c α * d α := by
        rw [Finset.prod_mul_distrib]
        ac_rfl
      _ = _ := by rw [hflip]; ac_rfl
  simp only [weylDenominator, Units.val_inv_eq_inv_val]
  change (y.val.2 : ℂ) * (∏ α ∈ P, cartanDenominatorFactor y.val.1 α) =
    (-1) ^ (Q \ P).card * ((x.val.2 : ℂ) * ∏ α ∈ P, d α)
  rw [hy₂, hprod, mul_assoc, hbalance]
  ac_rfl

/-- The denominator on the imaginary-root cover transforms by the imaginary signature. -/
theorem weylDenominator_imaginaryRhoCoverWeylHom (hP : R.IsCartanPositiveSystem 𝔥 P)
    (x : R.rhoCover 𝔥 (P.filter imaginary)) :
    R.weylDenominator 𝔥 (P.filter imaginary) (imaginaryRhoCoverWeylHom hI h𝔥 n hP x) =
      R.imaginarySignature 𝔥 (P.filter imaginary)
        ((P.filter imaginary).image (R.normalizerTransport hI h𝔥 n)) *
          R.weylDenominator 𝔥 (P.filter imaginary) x := by
  have hP' := isCartanPositiveSystem_image_normalizerTransport hI h𝔥 hP n
  have hdiff : ((P.filter imaginary).image (R.normalizerTransport hI h𝔥 n) \
      P.filter imaginary).filter imaginary =
      (P.filter imaginary).image (R.normalizerTransport hI h𝔥 n) \ P.filter imaginary := by
    rw [image_filter_imaginary_normalizerTransport]
    exact Finset.filter_eq_self.mpr fun α hα => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hα).1).2
  rw [imaginarySignature, hdiff]
  refine weylDenominator_weylConj hI h𝔥 n ?_ ?_ x _
    (coe_imaginaryRhoCoverWeylHom hI h𝔥 n hP x)
  · rw [image_filter_imaginary_normalizerTransport]
    exact fun _ => neg_mem_sdiff_imaginary hP hP'
  · rw [image_filter_imaginary_normalizerTransport]
    exact fun _ => neg_mem_sdiff_imaginary hP' hP

/-- The norm of the full denominator is Weyl invariant. -/
theorem norm_weylDenominator_rhoCoverWeylHom (hP : R.IsCartanPositiveSystem 𝔥 P)
    (x : R.rhoCover 𝔥 P) :
    ‖R.weylDenominator 𝔥 P (rhoCoverWeylHom hI h𝔥 hP n x)‖ = ‖R.weylDenominator 𝔥 P x‖ := by
  have hP' := isCartanPositiveSystem_image_normalizerTransport hI h𝔥 hP n
  rw [weylDenominator_weylConj hI h𝔥 n (fun _ => hP.neg_mem_sdiff hP')
    (fun _ => hP'.neg_mem_sdiff hP) x _ (coe_rhoCoverWeylHom hI h𝔥 hP n x),
    norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- The norm of the denominator is constant on a fiber of the cover. -/
theorem norm_weylDenominator_eq_of_same_base (x y : R.rhoCover 𝔥 P)
    (h : x.val.1 = y.val.1) :
    ‖R.weylDenominator 𝔥 P x‖ = ‖R.weylDenominator 𝔥 P y‖ := by
  have hnorm := norm_rhoCoverSecond_eq_of_subset (Finset.Subset.rfl (s := P)) x y h
  simp only [Finset.sdiff_self, rhoSquareCharacter_apply, Finset.prod_empty, Units.val_one,
    norm_one, Real.sqrt_one, mul_one] at hnorm
  simp only [weylDenominator, norm_mul, hnorm, h]

end Langlands.RealReductive.RealReductiveGroup
