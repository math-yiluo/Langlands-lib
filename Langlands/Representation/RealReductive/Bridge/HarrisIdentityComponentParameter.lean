import Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentTorusGroup
import Langlands.Representation.RealReductive.Bridge.HarrisMultiplierOneDiscreteSeriesCharacterReduction
import Langlands.Shimura.Unitary.RealPositivity

/-! # Diagonal coordinates of Harish-Chandra parameters for the multiplier-one Harris group -/

noncomputable section

open Algebra NumberField
open scoped Classical TensorProduct BigOperators

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

open Langlands.Shimura Langlands.Shimura.KottwitzReal
open SimilitudeAmbient
open RealReductiveGroup (rho)

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  [Module.Finite ℚ A]

local notation "I" => (E →+* ℝ)
local notation "B" => SimilitudeAmbient A
local notation "R°" => (harrisSimilitude D C).identityComponent
local notation "S°" => (R°).zeroReductive (isInnerType_harrisIdentityComponent D C)
local notation "Z" => (R°).zeroGroup
local notation "𝔤" => (S°).lieAlgebra
local notation "𝔱" => harrisIdentityComponentTorus D C
local notation "angles" => harrisIdentityComponentAngles D C
local notation "e" => harrisIdentityComponentAngleBasis D C
local notation "root" => harrisIdentityComponentRoot D C
local notation "κ" => (2 * (n : ℝ))
local notation "mat" => harrisAmbientMatrices D C

variable [Fintype (E →+* ℝ)]

private theorem kappa_pos (hn : 0 < n) : 0 < κ := by
  positivity

/-- The Harris ambient trace form in the multiplier-one chart. -/
theorem traceForm_harrisIdentityComponent (X Y : 𝔤) :
    traceForm (X : B) (Y : B) =
      ∑ τ, κ * (Matrix.trace (mat (X : B) τ * mat (Y : B) τ)).re := by
  have hx := ((mem_harrisLie_matrices_iff D C).mp X.2).1
  change LinearMap.trace ℝ ((ℝ ⊗[ℚ] A) × ℝ)
    ((LinearMap.mulLeft ℝ (fst (X : B) * fst (Y : B))).prodMap
      (LinearMap.mulLeft ℝ (snd (X : B) * snd (Y : B)))) = _
  rw [LinearMap.trace_prodMap', hx, zero_mul, LinearMap.mulLeft_zero_eq_zero, map_zero,
    add_zero, ← trace_mulLeft_algEquiv (D.realMatrixEquiv C), map_mul, trace_mulLeft_pi]
  refine Finset.sum_congr rfl fun τ _ => ?_
  exact trace_mulLeft_matrix n _

/-- The negative ambient trace form is a constant multiple of the dot product on angles. -/
theorem neg_traceForm_harrisIdentityComponentAngles (s t : I → Fin n → ℝ) :
    -traceForm ((angles s).1 : B) ((angles t).1 : B) = κ * ∑ τ, ∑ a, s τ a * t τ a := by
  rw [traceForm_harrisIdentityComponent D C, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [harrisIdentityComponentAngles_matrices D C, harrisIdentityComponentAngles_matrices D C,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum, Finset.mul_sum]
  have he (a : Fin n) :
      ((Complex.I * (s τ a : ℂ)) * (Complex.I * (t τ a : ℂ))).re = -(s τ a * t τ a) := by
    simp
  simp only [he, Finset.sum_neg_distrib, mul_neg, neg_neg, Finset.mul_sum]

/-- The angle basis spans the torus, with the angles as its coefficients. -/
theorem harrisIdentityComponentAngles_sum (t : I → Fin n → ℝ) :
    angles t = ∑ τ, ∑ a, t τ a • e τ a := by
  apply (angles).symm.injective
  simp only [LinearEquiv.symm_apply_apply, map_sum, map_smul,
    harrisIdentityComponentAngleBasis]
  funext τ a
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  rw [Finset.sum_eq_single τ]
  · simp [Pi.single_apply]
  · intro υ _ hυ
    simp [Ne.symm hυ]
  · simp

/-- The real-linear form with a prescribed real array of diagonal coefficients. -/
def harrisIdentityComponentTorusForm (f : I → Fin n → ℝ) : 𝔱 →ₗ[ℝ] ℂ :=
  ∑ τ, ∑ a, f τ a • harrisIdentityComponentTorusEntry D C τ a

omit [Module.Finite ℚ A] in
/-- Its values are the sum of the coefficient times each corresponding diagonal entry. -/
theorem harrisIdentityComponentTorusForm_apply (f : I → Fin n → ℝ) (X : 𝔱) :
    harrisIdentityComponentTorusForm D C f X =
      ∑ τ, ∑ a, (f τ a : ℂ) * mat (X.1 : B) τ a a := by
  simp [harrisIdentityComponentTorusForm, LinearMap.sum_apply, Complex.real_smul]

@[simp] theorem harrisIdentityComponentTorusForm_angleBasis (f : I → Fin n → ℝ) (τ : I)
    (a : Fin n) : harrisIdentityComponentTorusForm D C f (e τ a) = (f τ a : ℂ) * Complex.I := by
  rw [harrisIdentityComponentTorusForm_apply D C]
  simp only [harrisIdentityComponentAngleBasis_entry]
  rw [Finset.sum_eq_single τ]
  · simp [mul_ite]
  · intro υ _ hυ
    simp [hυ]
  · simp

/-- Agreement on the angle basis determines a real-linear torus form. -/
theorem harrisIdentityComponentTorusForm_ext {lam μ : 𝔱 →ₗ[ℝ] ℂ}
    (h : ∀ τ a, lam (e τ a) = μ (e τ a)) : lam = μ := by
  ext X
  obtain ⟨t, rfl⟩ := (angles).surjective X
  simp [harrisIdentityComponentAngles_sum D C t, h]

omit [NumberField E] [IsTotallyReal E] in
private theorem dot_single (t : I → Fin n → ℝ) (τ : I) (a : Fin n) :
    ∑ υ, ∑ b, (Pi.single τ (Pi.single a (1 : ℝ)) : I → Fin n → ℝ) υ b * t υ b =
      t τ a := by
  rw [Finset.sum_eq_single τ]
  · simp [Pi.single_apply, ite_mul]
  · intro υ _ hυ
    simp [Pi.single_eq_of_ne hυ]
  · simp

omit [NumberField E] [IsTotallyReal E] in
private theorem dot_smul_sub_single (t : I → Fin n → ℝ) (τ : I) (a b : Fin n) (c : ℝ) :
    let sa : I → Fin n → ℝ := Pi.single τ (Pi.single a 1)
    let sb : I → Fin n → ℝ := Pi.single τ (Pi.single b 1)
    ∑ υ, ∑ d, (c • (sa - sb)) υ d * t υ d = c * (t τ a - t τ b) := by
  intro sa sb
  change (∑ υ, ∑ d, (c * (sa υ d - sb υ d)) * t υ d) = _
  calc
    _ = c * (∑ υ, ∑ d, (sa υ d - sb υ d) * t υ d) := by
      simp only [mul_assoc, Finset.mul_sum]
    _ = _ := by
      simp only [sub_mul, Finset.sum_sub_distrib, sa, sb, dot_single]

omit [Fintype (E →+* ℝ)] in
/-- On the angle chart the imaginary part of a root is the difference of two angles. -/
theorem im_harrisIdentityComponentRoot_angles (τ : I) (a b : Fin n)
    (t : I → Fin n → ℝ) :
    (root τ a b (angles t)).im = t τ a - t τ b := by
  simp only [harrisIdentityComponentRoot_apply, harrisIdentityComponentAngles_matrices,
    Matrix.diagonal_apply_eq, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add, Complex.ofReal_re]

private theorem isCorootVector_root (τ : I) (a b : Fin n) :
    (S°).IsCorootVector 𝔱 (root τ a b) (κ⁻¹ • (e τ a - e τ b)) := by
  intro X
  obtain ⟨t, rfl⟩ := (angles).surjective X
  let sa : I → Fin n → ℝ := Pi.single τ (Pi.single a 1)
  let sb : I → Fin n → ℝ := Pi.single τ (Pi.single b 1)
  change -traceForm ((κ⁻¹ • (angles sa - angles sb)).1 : B) ((angles t).1 : B) =
    (root τ a b (angles t)).im
  have hm : angles (κ⁻¹ • (sa - sb)) = κ⁻¹ • (angles sa - angles sb) :=
    ((angles).map_smul (κ⁻¹ : ℝ) (sa - sb)).trans
      (congrArg (fun H : 𝔱 => κ⁻¹ • H) ((angles).map_sub sa sb))
  have hκ := (kappa_pos (Nat.zero_lt_of_lt D.rank_gt_one)).ne'
  calc
    _ = -traceForm ((angles (κ⁻¹ • (sa - sb))).1 : B) ((angles t).1 : B) :=
      congrArg (fun H : 𝔱 => -traceForm (H.1 : B) ((angles t).1 : B)) hm.symm
    _ = κ * (∑ υ, ∑ c, (κ⁻¹ • (sa - sb)) υ c * t υ c) :=
      neg_traceForm_harrisIdentityComponentAngles D C _ t
    _ = κ * (κ⁻¹ * (t τ a - t τ b)) :=
      congrArg (κ * ·) (dot_smul_sub_single t τ a b κ⁻¹)
    _ = t τ a - t τ b := by rw [← mul_assoc, mul_inv_cancel₀ hκ, one_mul]
    _ = _ := (im_harrisIdentityComponentRoot_angles D C τ a b t).symm

private theorem corootVector_unique {α : 𝔱 →ₗ[ℝ] ℂ} {H K : 𝔱}
    (hH : (S°).IsCorootVector 𝔱 α H) (hK : (S°).IsCorootVector 𝔱 α K) : H = K := by
  obtain ⟨s, rfl⟩ := (angles).surjective H
  obtain ⟨t, rfl⟩ := (angles).surjective K
  congr 1
  funext υ c
  let r : I → Fin n → ℝ := Pi.single υ (Pi.single c 1)
  have hh := (hH (angles r)).trans (hK (angles r)).symm
  change -traceForm ((angles s).1 : B) ((angles r).1 : B) =
    -traceForm ((angles t).1 : B) ((angles r).1 : B) at hh
  rw [neg_traceForm_harrisIdentityComponentAngles D C,
    neg_traceForm_harrisIdentityComponentAngles D C] at hh
  have hκ := (kappa_pos (Nat.zero_lt_of_lt D.rank_gt_one)).ne'
  have hh := mul_left_cancel₀ hκ hh
  simp_rw [mul_comm _ (r _ _)] at hh
  simpa only [r, dot_single] using hh

private theorem corootVector_root (τ : I) (a b : Fin n) :
    (S°).corootVector 𝔱 (root τ a b) = κ⁻¹ • (e τ a - e τ b) := by
  have hc := isCorootVector_root D C τ a b
  exact corootVector_unique D C ((S°).isCorootVector_corootVector 𝔱 ⟨_, hc⟩) hc

/-- The root pairing is the difference of the imaginary parts on its two angle vectors,
divided by the trace normalization. -/
theorem rootPairing_harrisIdentityComponentRoot (lam : 𝔱 →ₗ[ℝ] ℂ) (τ : I) (a b : Fin n) :
    (S°).rootPairing 𝔱 lam (root τ a b) =
      ((lam (e τ a)).im - (lam (e τ b)).im) / κ := by
  rw [RealReductiveGroup.rootPairing, corootVector_root D C, map_smul, map_sub]
  change (((κ⁻¹ : ℝ) : ℂ) * (lam (e τ a) - lam (e τ b))).im = _
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.sub_im, div_eq_mul_inv]
  exact mul_comm _ _

omit [Fintype (E →+* ℝ)] in
/-- The imaginary parts of the form on the angle basis are its real weight coordinates. -/
def harrisIdentityComponentTorusCoefficients (lam : 𝔱 →ₗ[ℝ] ℂ) : I → Fin n → ℝ :=
  fun τ a => (lam (e τ a)).im

local notation "coeff" => harrisIdentityComponentTorusCoefficients D C

/-- Regularity is injectivity of the weight coordinates within each real-place block. -/
theorem isRegularParameter_harrisIdentityComponentTorus_iff (lam : 𝔱 →ₗ[ℝ] ℂ) :
    (S°).IsRegularParameter 𝔱 lam ↔ ∀ τ, Function.Injective (coeff lam τ) := by
  have hκ := (kappa_pos (Nat.zero_lt_of_lt D.rank_gt_one)).ne'
  constructor
  · intro h τ a b he
    by_contra hab
    have hn := h _ ((isRoot_harrisIdentityComponentTorus_iff D C _).mpr ⟨τ, a, b, hab, rfl⟩)
    rw [rootPairing_harrisIdentityComponentRoot D C] at hn
    exact hn (div_eq_zero_iff.mpr (Or.inl (sub_eq_zero.mpr he)))
  · intro h α hα
    obtain ⟨τ, a, b, hab, rfl⟩ := (isRoot_harrisIdentityComponentTorus_iff D C α).mp hα
    rw [rootPairing_harrisIdentityComponentRoot D C]
    exact div_ne_zero (sub_ne_zero.mpr (fun he => hab (h τ he))) hκ

/-- In a positive system making a regular parameter dominant, the root from `b` to `a`
is positive exactly when the parameter coordinate at `a` exceeds the one at `b`. -/
theorem harrisIdentityComponentRoot_mem_positiveSystem_iff {lam : 𝔱 →ₗ[ℝ] ℂ}
    {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : (S°).IsPositiveSystem 𝔱 Δ)
    (hdom : (S°).IsDominant 𝔱 Δ lam) (hreg : (S°).IsRegularParameter 𝔱 lam)
    (τ : I) (a b : Fin n) : root τ a b ∈ Δ ↔ coeff lam τ b < coeff lam τ a := by
  have hκ := kappa_pos (Nat.zero_lt_of_lt D.rank_gt_one)
  constructor
  · intro h
    have hr := RealReductiveGroup.IsPositiveSystem.isRoot (S°) 𝔱 hΔ h
    have hp := lt_of_le_of_ne (hdom _ h) (hreg _ hr).symm
    rw [rootPairing_harrisIdentityComponentRoot D C] at hp
    exact sub_pos.mp ((div_pos_iff_of_pos_right hκ).mp hp)
  · intro hab
    obtain ⟨X, hX, rfl⟩ := hΔ
    obtain ⟨t, rfl⟩ := (angles).surjective X
    have hne : a ≠ b := fun he => (ne_of_lt hab) (congrArg (coeff lam τ) he.symm)
    have hr := (isRoot_harrisIdentityComponentTorus_iff D C _).mpr ⟨τ, a, b, hne, rfl⟩
    have ht : t τ a ≠ t τ b := by
      intro he
      apply hX _ hr
      rw [harrisIdentityComponentRoot_apply, harrisIdentityComponentAngles_matrices,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, he, sub_self]
    change (S°).IsRoot 𝔱 (root τ a b) ∧ 0 < (root τ a b (angles t)).im
    refine ⟨hr, ?_⟩
    rw [im_harrisIdentityComponentRoot_angles D C, sub_pos]
    by_contra! hle
    have hrev : root τ b a ∈ (S°).positiveRootsOf 𝔱 (angles t) := by
      refine ⟨(isRoot_harrisIdentityComponentTorus_iff D C _).mpr ⟨τ, b, a, hne.symm, rfl⟩, ?_⟩
      rw [im_harrisIdentityComponentRoot_angles D C, sub_pos]
      exact lt_of_le_of_ne hle ht
    have hrp := hdom _ hrev
    rw [rootPairing_harrisIdentityComponentRoot D C] at hrp
    have hdiff := mul_nonneg hrp hκ.le
    rw [div_mul_cancel₀ _ hκ.ne'] at hdiff
    exact (not_le_of_gt hab) (sub_nonneg.mp hdiff)

omit [Fintype (E →+* ℝ)] in
private theorem exp_angleBasis_period (τ : I) (a : Fin n) :
    (S°).exp (((2 * Real.pi : ℝ) • e τ a).1) = 1 := by
  let s : I → Fin n → ℝ := Pi.single τ (Pi.single a 1)
  have hx : (2 * Real.pi : ℝ) • e τ a = angles ((2 * Real.pi : ℝ) • s) :=
    ((angles).map_smul (2 * Real.pi : ℝ) s).symm
  rw [hx]
  apply harrisIdentityComponent_pointMatrices_injective D C
  funext υ
  change pointMatrices D C (((S°).exp (angles ((2 * Real.pi : ℝ) • s)).1).1.1) υ =
    pointMatrices D C 1 υ
  rw [harrisIdentityComponent_exp_angles D C, pointMatrices_one, Pi.one_apply,
    ← Matrix.diagonal_one]
  congr 1
  funext c
  by_cases hυ : υ = τ
  · subst υ
    by_cases hc : c = a
    · subst c
      simp only [s, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, mul_comm Complex.I] using
        Complex.exp_two_pi_mul_I
    · simp [s, Pi.single_eq_of_ne hc]
  · simp [s, Pi.single_eq_of_ne hυ]

omit [Fintype (E →+* ℝ)] in
/-- Differentials of torus characters have integral imaginary evaluations on the angle basis. -/
theorem exists_int_of_isAnalyticallyIntegral_harrisIdentityComponentTorus
    {ν : 𝔱 →ₗ[ℝ] ℂ} (hν : (S°).IsAnalyticallyIntegral 𝔱 ν) (τ : I) (a : Fin n) :
    ∃ m : ℤ, ν (e τ a) = (m : ℂ) * Complex.I := by
  obtain ⟨ξ, -, hξ⟩ := hν
  have hexp := hξ ((2 * Real.pi : ℝ) • e τ a) 1 (exp_angleBasis_period D C τ a).symm
  rw [map_one, Units.val_one, ν.map_smul] at hexp
  change 1 = Complex.exp (((2 * Real.pi : ℝ) : ℂ) * ν (e τ a)) at hexp
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp.symm
  have hπ : (((2 * Real.pi : ℝ) : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  refine ⟨m, mul_left_cancel₀ hπ ?_⟩
  refine hm.trans ?_
  push_cast
  ring

/-- The place and ordered pair indexing each positive root of a coordinate parameter. -/
def harrisPositiveRootIndices {I₀ : Type*} [Fintype I₀] {n₀ : ℕ} (lamH : I₀ → Fin n₀ → ℝ) :
    Finset (I₀ × Fin n₀ × Fin n₀) :=
  Finset.univ.filter fun p => lamH p.1 p.2.2 < lamH p.1 p.2.1

omit [Fintype (E →+* ℝ)] in
/-- The torus root represented by a place and ordered pair. -/
def harrisIdentityComponentRootAt (p : I × Fin n × Fin n) : 𝔱 →ₗ[ℝ] ℂ :=
  root p.1 p.2.1 p.2.2

/-- In a dominant positive system, the roots are indexed by the positive coordinate pairs. -/
theorem harrisIdentityComponentPositiveRoots_eq_image {lam : 𝔱 →ₗ[ℝ] ℂ}
    {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : (S°).IsPositiveSystem 𝔱 Δ)
    (hdom : (S°).IsDominant 𝔱 Δ lam) (hreg : (S°).IsRegularParameter 𝔱 lam) :
    Δ = harrisIdentityComponentRootAt D C '' ↑(harrisPositiveRootIndices (coeff lam)) := by
  ext α
  constructor
  · intro hm
    have hr := RealReductiveGroup.IsPositiveSystem.isRoot (S°) 𝔱 hΔ hm
    obtain ⟨τ, a, b, _, rfl⟩ := (isRoot_harrisIdentityComponentTorus_iff D C α).mp hr
    refine ⟨(τ, a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact (harrisIdentityComponentRoot_mem_positiveSystem_iff D C hΔ hdom hreg τ a b).mp hm
  · rintro ⟨⟨τ, a, b⟩, hp, rfl⟩
    exact (harrisIdentityComponentRoot_mem_positiveSystem_iff D C hΔ hdom hreg τ a b).mpr
      (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2

/-- Distinct positive indices give distinct roots. -/
theorem harrisIdentityComponentRootAt_injOn (lamH : I → Fin n → ℝ) :
    (↑(harrisPositiveRootIndices lamH) : Set (I × Fin n × Fin n)).InjOn
      (harrisIdentityComponentRootAt D C) := by
  rintro ⟨τ, a, b⟩ hp ⟨υ, c, d⟩ _ h
  have hlt : lamH τ b < lamH τ a := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
  have hab : a ≠ b := fun he => (ne_of_lt hlt) (congrArg (lamH τ) he.symm)
  obtain ⟨rfl, rfl, rfl⟩ := harrisIdentityComponentRoot_injective D C hab h
  rfl

/-- Harish-Chandra's half-sum in the angle coordinates of a regular dominant parameter. -/
theorem rho_harrisIdentityComponentTorus {lam : 𝔱 →ₗ[ℝ] ℂ}
    {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : (S°).IsPositiveSystem 𝔱 Δ)
    (hdom : (S°).IsDominant 𝔱 Δ lam) (hreg : (S°).IsRegularParameter 𝔱 lam) :
    rho Δ = harrisIdentityComponentTorusForm D C (harrisPositiveHalfSum (coeff lam)) := by
  apply harrisIdentityComponentTorusForm_ext D C
  intro τ c
  rw [harrisIdentityComponentTorusForm_angleBasis, rho,
    harrisIdentityComponentPositiveRoots_eq_image D C hΔ hdom hreg,
    finsum_mem_image (f := fun α => α) (harrisIdentityComponentRootAt_injOn D C (coeff lam)),
    finsum_mem_coe_finset]
  simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply]
  rw [harrisPositiveRootIndices, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single τ]
  · have he (a b : Fin n) :
        (if coeff lam τ b < coeff lam τ a then
            harrisIdentityComponentRootAt D C (τ, a, b) (e τ c) else 0) =
          ((if coeff lam τ b < coeff lam τ a then
            (if c = a then 1 else 0) - (if c = b then 1 else 0) else 0 : ℝ) : ℂ) * Complex.I := by
      by_cases h : coeff lam τ b < coeff lam τ a
      · simp only [h, ite_true, harrisIdentityComponentRootAt, harrisIdentityComponentRoot_apply,
          harrisIdentityComponentAngleBasis_entry, true_and, Complex.ofReal_sub]
        simp only [sub_mul, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero,
          ite_mul, one_mul, zero_mul]
        simp only [eq_comm (a := a) (b := c), eq_comm (a := b) (b := c)]
      · simp [h]
    simp only [he, ← Finset.sum_mul, ← Complex.ofReal_sum, harrisPositiveHalfSum,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  · intro υ _ hυ
    simp [harrisIdentityComponentRootAt, harrisIdentityComponentRoot_apply,
      harrisIdentityComponentAngleBasis_entry, hυ]
  · simp

/-- A regular Harish-Chandra parameter has real weight coordinates in the shifted
integer lattice, with pairwise distinct coordinates at each real place. -/
theorem harrisIdentityComponent_parameter_coordinates {lam : 𝔱 →ₗ[ℝ] ℂ}
    (hlam : (S°).IsHarishChandraParameter 𝔱 lam) (hreg : (S°).IsRegularParameter 𝔱 lam) :
    IsHarrisTorusWeight D C lam (coeff lam) ∧ (∀ τ, Function.Injective (coeff lam τ)) ∧
      (∀ τ c, ∃ m : ℤ, coeff lam τ c = (m : ℝ) + (((n : ℝ) - 1) / 2 - (c.val : ℝ))) := by
  obtain ⟨Δ, hΔ, hdom, hint⟩ := hlam
  have hrho := rho_harrisIdentityComponentTorus D C hΔ hdom hreg
  have hvals (τ : I) (a : Fin n) :
      ∃ m : ℤ, coeff lam τ a = (m : ℝ) + harrisPositiveHalfSum (coeff lam) τ a ∧
        lam (e τ a) = (coeff lam τ a : ℂ) * Complex.I := by
    obtain ⟨m, hm⟩ := exists_int_of_isAnalyticallyIntegral_harrisIdentityComponentTorus D C hint τ a
    rw [LinearMap.sub_apply, hrho, harrisIdentityComponentTorusForm_angleBasis] at hm
    have hv : lam (e τ a) =
        (((m : ℝ) + harrisPositiveHalfSum (coeff lam) τ a : ℝ) : ℂ) * Complex.I := by
      refine (sub_eq_iff_eq_add.mp hm).trans ?_
      push_cast
      ring
    have hc : coeff lam τ a = (m : ℝ) + harrisPositiveHalfSum (coeff lam) τ a := by
      change (lam (e τ a)).im = _
      rw [hv]
      simp
    exact ⟨m, hc, hv.trans (congrArg (fun x : ℝ => (x : ℂ) * Complex.I) hc.symm)⟩
  have heq : lam = harrisIdentityComponentTorusForm D C (coeff lam) := by
    apply harrisIdentityComponentTorusForm_ext D C
    intro τ a
    obtain ⟨_, _, hv⟩ := hvals τ a
    rw [harrisIdentityComponentTorusForm_angleBasis]
    exact hv
  have hinj := (isRegularParameter_harrisIdentityComponentTorus_iff D C lam).mp hreg
  refine ⟨fun X => (DFunLike.congr_fun heq X).trans (harrisIdentityComponentTorusForm_apply D C _ X),
    hinj, ?_⟩
  choose σ hσanti using fun τ => exists_perm_strictAnti_comp (coeff lam τ) (hinj τ)
  have hσ : ∀ τ i j, coeff lam τ (σ τ j) < coeff lam τ (σ τ i) ↔ i < j :=
    fun τ _ _ => StrictAnti.lt_iff_gt (f := coeff lam τ ∘ σ τ) (hσanti τ)
  intro τ c
  obtain ⟨m, hm, _⟩ := hvals τ c
  let j := (σ τ).symm c
  have hshift := harrisPositiveHalfSum_apply_perm (coeff lam) σ hσ τ j
  change harrisPositiveHalfSum (coeff lam) τ (σ τ ((σ τ).symm c)) =
    ((n : ℝ) - 1) / 2 - (j.val : ℝ) at hshift
  rw [Equiv.apply_symm_apply] at hshift
  refine ⟨m + (c.val : ℤ) - (j.val : ℤ), ?_⟩
  rw [hm, hshift]
  push_cast
  ring

end Langlands.RealReductive.Bridge
