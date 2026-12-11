import Langlands.Representation.RealReductive.CartanInvariantIntegralChange
import Langlands.Representation.RealReductive.CartanRootComplexConjugation

/-! # The phase of the invariant integral on the imaginary-root cover -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Classical MeasureTheory Langlands.QuotientIntegration

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {Φ Φ₀ ΦI : Finset (𝔥 →ₗ[ℝ] ℂ)}

private theorem cartanDenominatorFactor_ne_zero (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) {α : 𝔥 →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot 𝔥 α)
    (h : R.cartanSubgroup 𝔥) (hreg : R.IsRegular ((h : R.zeroGroup) : G)) :
    cartanDenominatorFactor h α ≠ 0 := by
  intro hEq
  have hOne := (sub_eq_zero.mp hEq).symm
  have hc : (R.cartanRootCharacter 𝔥 α h : ℂ) = 1 := by
    simpa [inv_inv] using congrArg Inv.inv hOne
  exact cartanRootCharacter_ne_one_of_regular hR h𝔥 hα h hreg hc

/-- The imaginary denominator is nonzero over any regular Cartan element. -/
theorem imaginaryWeylDenominator_ne_zero_of_isRegular (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) (hΦI : ∀ α ∈ ΦI, R.IsImaginaryCartanRoot 𝔥 α)
    (x : R.rhoCover 𝔥 ΦI) (hx : R.IsRegular (x.val.1 : G)) :
    R.weylDenominator 𝔥 ΦI x ≠ 0 := by
  refine mul_ne_zero x.val.2.ne_zero (Finset.prod_ne_zero_iff.mpr fun α hα => ?_)
  simpa only [cartanDenominatorFactor, Units.val_inv_eq_inv_val] using
    cartanDenominatorFactor_ne_zero hR h𝔥 (hΦI α hα).1 x.val.1 hx

private theorem conj_eq_inv_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    starRingEnd ℂ z = z⁻¹ := by
  have hz₀ : z ≠ 0 := by
    rintro rfl
    simp at hz
  apply mul_left_cancel₀ hz₀
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one,
    mul_inv_cancel₀ hz₀]

/-- Complex conjugation of the imaginary denominator contributes one minus sign
per positive imaginary root. -/
theorem conj_imaginaryWeylDenominator (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hΦI : ∀ α ∈ ΦI, R.IsImaginaryCartanRoot 𝔥 α) (x : R.rhoCover 𝔥 ΦI) :
    starRingEnd ℂ (R.weylDenominator 𝔥 ΦI x) = (-1) ^ ΦI.card * R.weylDenominator 𝔥 ΦI x := by
  let z : ℂ := x.val.2
  let q (α : 𝔥 →ₗ[ℝ] ℂ) : ℂ := R.cartanRootCharacter 𝔥 α x.val.1
  have hzSq : z ^ 2 = ∏ α ∈ ΦI, q α := by
    have h := congrArg (Units.coeHom ℂ) ((R.mem_rhoCover 𝔥).mp x.2)
    simpa only [rhoSquareCharacter_apply, map_pow, map_prod, Units.coeHom_apply] using h
  have hq (α : 𝔥 →ₗ[ℝ] ℂ) (hα : α ∈ ΦI) : ‖q α‖ = 1 :=
    norm_cartanRootCharacter_of_imaginary h𝔥 (hΦI α hα) x.val.1
  have hzNormSq : ‖z‖ ^ 2 = 1 := by
    rw [← norm_pow, hzSq, norm_prod, Finset.prod_eq_one hq]
  have hzNorm : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have hFactors :
      (∏ α ∈ ΦI, starRingEnd ℂ (1 - (q α)⁻¹)) =
        ∏ α ∈ ΦI, (-1 : ℂ) * (q α * (1 - (q α)⁻¹)) := by
    refine Finset.prod_congr rfl fun α hα => ?_
    rw [map_sub, map_one, map_inv₀, conj_eq_inv_of_norm_eq_one (hq α hα), inv_inv,
      mul_sub, mul_one, mul_inv_cancel₀ (Units.ne_zero (R.cartanRootCharacter 𝔥 α x.val.1))]
    ring
  change starRingEnd ℂ (z * ∏ α ∈ ΦI, (1 - ((R.cartanRootCharacter 𝔥 α x.val.1)⁻¹ : ℂˣ).val)) =
    (-1) ^ ΦI.card * (z * ∏ α ∈ ΦI, (1 - ((R.cartanRootCharacter 𝔥 α x.val.1)⁻¹ : ℂˣ).val))
  simp only [Units.val_inv_eq_inv_val]
  change starRingEnd ℂ (z * ∏ α ∈ ΦI, (1 - (q α)⁻¹)) =
    (-1) ^ ΦI.card * (z * ∏ α ∈ ΦI, (1 - (q α)⁻¹))
  rw [map_mul, map_prod, conj_eq_inv_of_norm_eq_one hzNorm, hFactors, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_const, ← hzSq]
  rw [mul_left_comm z⁻¹, ← mul_assoc z⁻¹, pow_two, inv_mul_cancel_left₀ x.val.2.ne_zero]

private theorem isImaginaryCartanRoot_conjugate_iff {α : 𝔥 →ₗ[ℝ] ℂ}
    (hα : R.IsCartanRoot 𝔥 α) :
    R.IsImaginaryCartanRoot 𝔥 (conjugateCartanRoot α) ↔ R.IsImaginaryCartanRoot 𝔥 α := by
  simp only [IsImaginaryCartanRoot, conjugateCartanRoot_apply, Complex.conj_re,
    isCartanRoot_conjugate hα, hα, true_and]

private theorem isRealCartanRoot_conjugate_iff {α : 𝔥 →ₗ[ℝ] ℂ}
    (hα : R.IsCartanRoot 𝔥 α) :
    R.IsRealCartanRoot 𝔥 (conjugateCartanRoot α) ↔ R.IsRealCartanRoot 𝔥 α := by
  simp only [IsRealCartanRoot, conjugateCartanRoot_apply, Complex.conj_im,
    isCartanRoot_conjugate hα, hα, neg_eq_zero, true_and]

private theorem mem_sdiff_imaginary_conjugate (hΦ₀ : R.IsCartanPositiveSystem 𝔥 Φ₀)
    (hI : Φ₀.filter (R.IsImaginaryCartanRoot 𝔥) = ΦI) {X : 𝔥}
    (hAdapt : ∀ α ∈ Φ₀, ¬ R.IsImaginaryCartanRoot 𝔥 α → 0 < (α X).re)
    {α : 𝔥 →ₗ[ℝ] ℂ} (hα : α ∈ Φ₀ \ ΦI) : conjugateCartanRoot α ∈ Φ₀ \ ΦI := by
  obtain ⟨hα₀, hαI⟩ := Finset.mem_sdiff.mp hα
  have hr := hΦ₀.isCartanRoot hα₀
  have ha : ¬ R.IsImaginaryCartanRoot 𝔥 α :=
    fun hi => hαI (hI ▸ Finset.mem_filter.mpr ⟨hα₀, hi⟩)
  let β := conjugateCartanRoot α
  have hb : ¬ R.IsImaginaryCartanRoot 𝔥 β :=
    mt (isImaginaryCartanRoot_conjugate_iff hr).mp ha
  have hβ : β ∈ Φ₀ := by
    rcases (hΦ₀.1 β).mp (isCartanRoot_conjugate hr) with hm | hm
    · exact hm
    · have hbn : ¬ R.IsImaginaryCartanRoot 𝔥 (-β) := by
        have hi := hΦ₀.isImaginaryCartanRoot_neg_iff hm
        rw [neg_neg] at hi
        exact mt hi.mpr hb
      have h := hAdapt (-β) hm hbn
      change 0 < ((-conjugateCartanRoot α) X).re at h
      simp only [LinearMap.neg_apply, conjugateCartanRoot_apply, Complex.neg_re, Complex.conj_re]
        at h
      exact (not_lt_of_ge (hAdapt α hα₀ ha).le (neg_pos.mp h)).elim
  exact Finset.mem_sdiff.mpr ⟨hβ, fun hm => hb (Finset.mem_filter.mp (hI ▸ hm)).2⟩

private theorem norm_signedCartanDenominatorFactor (h : R.cartanSubgroup 𝔥)
    (α : 𝔥 →ₗ[ℝ] ℂ) :
    ‖signedCartanDenominatorFactor h α‖ = ‖cartanDenominatorFactor h α‖ := by
  by_cases hα : R.IsRealCartanRoot 𝔥 α
  · simp [signedCartanDenominatorFactor, hα, Complex.norm_real]
  · simp [signedCartanDenominatorFactor, hα]

private theorem signedCartanDenominatorFactor_conjugate (h𝔥 : R.IsThetaStableCartan 𝔥)
    {α : 𝔥 →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot 𝔥 α) (h : R.cartanSubgroup 𝔥) :
    signedCartanDenominatorFactor h (conjugateCartanRoot α) =
      starRingEnd ℂ (signedCartanDenominatorFactor h α) := by
  have hd : cartanDenominatorFactor h (conjugateCartanRoot α) =
      starRingEnd ℂ (cartanDenominatorFactor h α) := by
    rw [cartanDenominatorFactor, cartanDenominatorFactor, cartanRootCharacter_conjugate h𝔥 hα,
      map_sub, map_one, map_inv₀]
  simp only [signedCartanDenominatorFactor, isRealCartanRoot_conjugate_iff hα, hd]
  split_ifs <;> simp

private theorem prod_signedCartanDenominatorFactor_eq_norm (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) (hΦ₀ : R.IsCartanPositiveSystem 𝔥 Φ₀)
    (hI : Φ₀.filter (R.IsImaginaryCartanRoot 𝔥) = ΦI) {X : 𝔥}
    (hAdapt : ∀ α ∈ Φ₀, ¬ R.IsImaginaryCartanRoot 𝔥 α → 0 < (α X).re)
    (h : R.cartanSubgroup 𝔥) (hreg : R.IsRegular ((h : R.zeroGroup) : G)) :
    (∏ α ∈ Φ₀ \ ΦI, signedCartanDenominatorFactor h α) =
      ↑(∏ α ∈ Φ₀ \ ΦI, ‖cartanDenominatorFactor h α‖) := by
  let S := Φ₀ \ ΦI
  let d := signedCartanDenominatorFactor h
  let p (α : 𝔥 →ₗ[ℝ] ℂ) : ℂ := d α / (‖d α‖ : ℂ)
  have hnorm (α : 𝔥 →ₗ[ℝ] ℂ) (hα : α ∈ S) : (‖d α‖ : ℂ) ≠ 0 := by
    rw [norm_signedCartanDenominatorFactor]
    exact_mod_cast norm_ne_zero_iff.mpr (cartanDenominatorFactor_ne_zero hR h𝔥
      (hΦ₀.isCartanRoot (Finset.mem_sdiff.mp hα).1) h hreg)
  have hp : ∏ α ∈ S, p α = 1 := by
    refine Finset.prod_involution (fun α _ => conjugateCartanRoot α) ?_ ?_
      (fun _ => mem_sdiff_imaginary_conjugate hΦ₀ hI hAdapt) (fun α _ => conjugateCartanRoot_conjugate α)
    · intro α hα
      have hd : d (conjugateCartanRoot α) = starRingEnd ℂ (d α) :=
        signedCartanDenominatorFactor_conjugate h𝔥
          (hΦ₀.isCartanRoot (Finset.mem_sdiff.mp hα).1) h
      dsimp only [p]
      rw [hd, Complex.norm_conj, div_mul_div_comm, Complex.mul_conj, ← pow_two,
        ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq, Complex.ofReal_pow,
        div_self (pow_ne_zero 2 (hnorm α hα))]
    · intro α hα hpα hEq
      have ha := LinearMap.congr_fun hEq
      have hr : R.IsRealCartanRoot 𝔥 α := by
        refine ⟨hΦ₀.isCartanRoot (Finset.mem_sdiff.mp hα).1, fun Y => ?_⟩
        have hi := congrArg Complex.im (ha Y)
        rw [conjugateCartanRoot_apply, Complex.conj_im] at hi
        exact neg_eq_self.mp hi
      apply hpα
      change d α / (‖d α‖ : ℂ) = 1
      rw [norm_signedCartanDenominatorFactor, show d α = ↑‖cartanDenominatorFactor h α‖ from
        ite_eq_left hr]
      exact div_self (by simpa only [d, norm_signedCartanDenominatorFactor] using hnorm α hα)
  have h := (div_eq_one_iff_eq (Finset.prod_ne_zero_iff.mpr hnorm)).mp
    (by simpa only [p, Finset.prod_div_distrib] using hp)
  rw [Complex.ofReal_prod]
  simpa only [d, norm_signedCartanDenominatorFactor] using h

/-- In the adapted system the signed denominator has the phase of the imaginary-root
denominator, with the second-coordinate phase of the change of covers. -/
theorem invariantIntegral_adapted_phase (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) (hΦ₀ : R.IsCartanPositiveSystem 𝔥 Φ₀)
    (hI : Φ₀.filter (R.IsImaginaryCartanRoot 𝔥) = ΦI) {X : 𝔥}
    (hAdapt : ∀ α ∈ Φ₀, ¬ R.IsImaginaryCartanRoot 𝔥 α → 0 < (α X).re)
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))) (f : R.zeroGroup → ℂ)
    (x₀ : R.rhoCover 𝔥 Φ₀) (xI : R.rhoCover 𝔥 ΦI) (hh : x₀.val.1 = xI.val.1)
    (hreg : R.IsRegular (((xI.val.1 : R.cartanSubgroup 𝔥) : R.zeroGroup) : G)) :
    let ζ : ℂ := (x₀.val.2 : ℂ) / ((xI.val.2 : ℂ) *
      (Real.sqrt ‖(R.rhoSquareCharacter 𝔥 (Φ₀ \ ΦI) xI.val.1 : ℂ)‖ : ℂ))
    R.invariantIntegral 𝔥 Φ₀ ν f x₀ = ζ * (R.weylDenominator 𝔥 ΦI xI *
        (‖R.weylDenominator 𝔥 Φ₀ x₀‖ / ‖R.weylDenominator 𝔥 ΦI xI‖ : ℝ) *
        cartanOrbitalIntegral 𝔥 ν (xI.val.1 : R.zeroGroup) f) := by
  let h := xI.val.1
  let d := cartanDenominatorFactor h
  let s := Real.sqrt ‖(R.rhoSquareCharacter 𝔥 (Φ₀ \ ΦI) h : ℂ)‖
  have hsub : ΦI ⊆ Φ₀ := hI ▸ Finset.filter_subset _ _
  have hnorm : ‖(x₀.val.2 : ℂ)‖ = ‖(xI.val.2 : ℂ)‖ * s :=
    norm_rhoCoverSecond_eq_of_subset hsub x₀ xI hh
  have hs : (s : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (norm_pos_iff.mpr (Units.ne_zero _))
  have hImaginary (α : 𝔥 →ₗ[ℝ] ℂ) (hα : α ∈ ΦI) : ¬ R.IsRealCartanRoot 𝔥 α := by
    intro hreal
    have him := (Finset.mem_filter.mp (hI ▸ hα)).2
    apply him.1.1
    ext Y
    exact Complex.ext (by simpa using him.2 Y) (by simpa using hreal.2 Y)
  have hcoeff : (∏ α ∈ ΦI, signedCartanDenominatorFactor h α) = ∏ α ∈ ΦI, d α :=
    Finset.prod_congr rfl fun α hα => ite_eq_right (hImaginary α hα)
  have hden₀ : R.weylDenominator 𝔥 Φ₀ x₀ = (x₀.val.2 : ℂ) * ∏ α ∈ Φ₀, d α := by
    simp only [weylDenominator, hh, d, h, cartanDenominatorFactor, Units.val_inv_eq_inv_val]
  have hdenI : R.weylDenominator 𝔥 ΦI xI = (xI.val.2 : ℂ) * ∏ α ∈ ΦI, d α := by
    simp only [weylDenominator, d, h, cartanDenominatorFactor, Units.val_inv_eq_inv_val]
  have hratio : ‖R.weylDenominator 𝔥 Φ₀ x₀‖ / ‖R.weylDenominator 𝔥 ΦI xI‖ =
      s * ∏ α ∈ Φ₀ \ ΦI, ‖d α‖ := by
    rw [hden₀, hdenI, norm_mul, norm_mul, hnorm, norm_prod, norm_prod, ← Finset.prod_sdiff hsub]
    have hi : ∏ α ∈ ΦI, ‖d α‖ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun α hα =>
      norm_ne_zero_iff.mpr (cartanDenominatorFactor_ne_zero hR h𝔥
        (hΦ₀.isCartanRoot (hsub hα)) h hreg)
    field_simp [norm_ne_zero_iff.mpr (Units.ne_zero xI.val.2), hi]
  dsimp only
  rw [invariantIntegral, realRootSign_mul_weylDenominator h𝔥, hh,
    ← Finset.prod_sdiff hsub, hcoeff,
    prod_signedCartanDenominatorFactor_eq_norm hR h𝔥 hΦ₀ hI hAdapt h hreg,
    hratio, hdenI]
  change ((x₀.val.2 : ℂ) * (↑(∏ α ∈ Φ₀ \ ΦI, ‖d α‖) * ∏ α ∈ ΦI, d α)) * _ =
    (x₀.val.2 : ℂ) / ((xI.val.2 : ℂ) * (s : ℂ)) *
      (((xI.val.2 : ℂ) * ∏ α ∈ ΦI, d α) * ↑(s * ∏ α ∈ Φ₀ \ ΦI, ‖d α‖) * _)
  push_cast
  field_simp [Units.ne_zero, hs]

/-- On a regular fiber, the Fourier integrand transfers up to the parity of the
complex roots that changed sign. -/
theorem invariantIntegral_fourier_transfer (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) (hΦ : R.IsCartanPositiveSystem 𝔥 Φ)
    (hΦ₀ : R.IsCartanPositiveSystem 𝔥 Φ₀)
    (hI : Φ₀.filter (R.IsImaginaryCartanRoot 𝔥) = ΦI)
    (hI' : Φ.filter (R.IsImaginaryCartanRoot 𝔥) = ΦI) {X : 𝔥}
    (hAdapt : ∀ α ∈ Φ₀, ¬ R.IsImaginaryCartanRoot 𝔥 α → 0 < (α X).re)
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))) (f : R.zeroGroup → ℂ)
    {η : R.rhoCover 𝔥 Φ →* ℂˣ} {ηI : R.rhoCover 𝔥 ΦI →* ℂˣ}
    (hTransfer : R.IsImaginaryCoverTransfer 𝔥 Φ Φ₀ ΦI η ηI)
    (x : R.rhoCover 𝔥 Φ) (x₀ : R.rhoCover 𝔥 Φ₀) (xI : R.rhoCover 𝔥 ΦI)
    (hx : x.val = R.rhoCoverTransfer 𝔥 Φ₀ Φ x₀) (hh : x₀.val.1 = xI.val.1)
    (hreg : R.IsRegular (((xI.val.1 : R.cartanSubgroup 𝔥) : R.zeroGroup) : G)) :
    R.invariantIntegral 𝔥 Φ ν f x * (↑((η x)⁻¹) : ℂ) =
      (-1) ^ ((Φ \ Φ₀).filter
        (fun α => ¬ R.IsRealCartanRoot 𝔥 α ∧ ¬ R.IsImaginaryCartanRoot 𝔥 α)).card *
      (R.weylDenominator 𝔥 ΦI xI *
        (‖R.weylDenominator 𝔥 Φ₀ x₀‖ / ‖R.weylDenominator 𝔥 ΦI xI‖ : ℝ) *
        cartanOrbitalIntegral 𝔥 ν (xI.val.1 : R.zeroGroup) f * (↑((ηI xI)⁻¹) : ℂ)) := by
  let ζ : ℂ := (x₀.val.2 : ℂ) / ((xI.val.2 : ℂ) *
    (Real.sqrt ‖(R.rhoSquareCharacter 𝔥 (Φ₀ \ ΦI) xI.val.1 : ℂ)‖ : ℂ))
  let κ : ℂ := ∏ α ∈ (Φ \ Φ₀).filter (R.IsRealCartanRoot 𝔥),
    (((SignType.sign (R.cartanRootCharacter 𝔥 α xI.val.1 : ℂ).re : SignType) : ℝ) : ℂ)
  let ε : ℂ := (-1) ^ ((Φ \ Φ₀).filter
    (fun α => ¬ R.IsRealCartanRoot 𝔥 α ∧ ¬ R.IsImaginaryCartanRoot 𝔥 α)).card
  let F : ℂ := R.weylDenominator 𝔥 ΦI xI *
    (‖R.weylDenominator 𝔥 Φ₀ x₀‖ / ‖R.weylDenominator 𝔥 ΦI xI‖ : ℝ) *
    cartanOrbitalIntegral 𝔥 ν (xI.val.1 : R.zeroGroup) f
  have hη : (ηI xI : ℂ) = (η x : ℂ) * ζ⁻¹ * κ := hTransfer x x₀ xI hx hh
  have hκ : κ * κ = 1 := by
    dsimp only [κ]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun α hα => ?_
    let c : ℂ := R.cartanRootCharacter 𝔥 α xI.val.1
    have hc : (c.re : ℂ) = c :=
      Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans
        (cartanRootCharacter_im_eq_zero_of_real h𝔥 (Finset.mem_filter.mp hα).2 xI.val.1).symm)
    have hn : c.re ≠ 0 := fun h => Units.ne_zero (R.cartanRootCharacter 𝔥 α xI.val.1)
      (hc.symm.trans (by simp [h]))
    change (↑((SignType.sign c.re : SignType) : ℝ) : ℂ) *
      (↑((SignType.sign c.re : SignType) : ℝ) : ℂ) = 1
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · simp [sign_neg hneg]
    · simp [sign_pos hpos]
  have hκn : κ ≠ 0 := fun h => by simp [h] at hκ
  have hκi : κ⁻¹ = κ := by
    calc
      κ⁻¹ = κ⁻¹ * (κ * κ) := by rw [hκ, mul_one]
      _ = κ := by rw [← mul_assoc, inv_mul_cancel₀ hκn, one_mul]
  have hRC : R.realComplexSign 𝔥 Φ₀ Φ x₀.val.1 = ε * κ := by
    rw [hh]
    rfl
  change R.invariantIntegral 𝔥 Φ ν f x * (↑((η x)⁻¹) : ℂ) =
    ε * (F * (↑((ηI xI)⁻¹) : ℂ))
  rw [invariantIntegral_transfer_of_imaginary_eq h𝔥 hΦ₀ hΦ (hI'.trans hI.symm) ν f x₀ x hx,
    hRC, invariantIntegral_adapted_phase hR h𝔥 hΦ₀ hI hAdapt ν f x₀ xI hh hreg,
    Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, hη, mul_inv, mul_inv, inv_inv, hκi]
  change ε * κ * (ζ * F) * (η x : ℂ)⁻¹ =
    ε * (F * ((η x : ℂ)⁻¹ * ζ * κ))
  ac_rfl

end Langlands.RealReductive.RealReductiveGroup
