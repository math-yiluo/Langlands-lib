import Langlands.Covering.KazhdanPatterson.KPRealAngleCovariance
import Langlands.Covering.KazhdanPatterson.KPRealSimpleNormalization
import Langlands.LocalFactor.Archimedean.Definitions
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealRankOneParity
import Langlands.Representation.Archimedean.RealBlockMultiplierNormalization

/-! # The real degree-one angle inverse -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Set
open Langlands.Archimedean.RealBlockFourierFinite
open Langlands.Archimedean.RealBlockMultiplier
open Langlands.Archimedean.RealSwapLandingRankOne
open Langlands.LocalFactor.Archimedean
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
open scoped Real _root_.Topology

/-- The real angle value with the ratio of Tate factors removed and an explicit
rotation shift. The lowest-mode phase is retained. -/
def kpRealLinearAngleValue (ε D : ℕ) (δ : ℝ) (F : ℝ → ℂ) (u : ℂ) (t : ℝ) : ℂ :=
  Complex.I ^ ε * rotationFourierMultiplier ε D F u (δ + t)

private theorem expMode_add_angle (k : ℤ) (a b : ℝ) :
    expMode k (a + b) = expMode k a * expMode k b := by
  simp only [expMode, Complex.ofReal_add, mul_add, add_mul, Complex.exp_add]

private theorem coeff_sum_expMode (j : ℤ) (A : Finset ℤ) (a : ℤ → ℂ) :
    coeff j (∑ k ∈ A, a k • expMode k) = ∑ k ∈ A, a k * coeff j (expMode k) := by
  induction A using Finset.induction_on with
  | empty => simp [coeff_zero_fun]
  | insert k A hk ih =>
    have hc : Continuous (∑ l ∈ A, a l • expMode l) := by
      have hs : (∑ l ∈ A, a l • expMode l) = fun t => ∑ l ∈ A, (a l • expMode l) t := by
        funext t
        simp only [Finset.sum_apply]
      rw [hs]
      exact continuous_finsetSum A fun l _ => (continuous_expMode l).const_smul (a l)
    rw [Finset.sum_insert hk, Finset.sum_insert hk,
      coeff_add ((continuous_expMode k).const_smul (a k)) hc, coeff_smul, ih]

private theorem kpRealLinearAngleValue_eq_sum (ε D : ℕ) (δ : ℝ) (F : ℝ → ℂ) (u : ℂ) :
    kpRealLinearAngleValue ε D δ F u =
      (2 * (π : ℂ))⁻¹ • ∑ k ∈ Finset.Icc (-(D : ℤ)) D,
        (Complex.I ^ ε * expMode k δ * genericMultiplier u (ε : ℤ) k * coeff k F) •
          expMode k := by
  funext t
  simp only [kpRealLinearAngleValue, rotationFourierMultiplier, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply]
  rw [← mul_assoc, mul_comm (Complex.I ^ ε) ((2 * (π : ℂ))⁻¹), mul_assoc,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [expMode_add_angle]
  ring

private theorem kpRealLinearAngleValue_mem_trigPoly (ε D : ℕ) (δ : ℝ) (F : ℝ → ℂ) (u : ℂ) :
    kpRealLinearAngleValue ε D δ F u ∈ trigPoly D := by
  rw [kpRealLinearAngleValue_eq_sum]
  refine (trigPoly D).smul_mem _ ((trigPoly D).sum_mem fun k hk => ?_)
  exact (trigPoly D).smul_mem _ (expMode_mem_trigPoly (abs_le.mpr (Finset.mem_Icc.mp hk)))

private theorem coeff_kpRealLinearAngleValue {D : ℕ} {F : ℝ → ℂ} (hF : F ∈ trigPoly D)
    (ε : ℕ) (δ : ℝ) (u : ℂ) (j : ℤ) :
    coeff j (kpRealLinearAngleValue ε D δ F u) =
      Complex.I ^ ε * expMode j δ * genericMultiplier u (ε : ℤ) j * coeff j F := by
  let A := Finset.Icc (-(D : ℤ)) D
  have hπ : 2 * (π : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [kpRealLinearAngleValue_eq_sum, coeff_smul, coeff_sum_expMode]
  change _ * (∑ k ∈ A, _ * coeff j (expMode k)) = _
  simp only [coeff_expMode, mul_ite, mul_zero, Finset.sum_ite_eq']
  by_cases hj : j ∈ A
  · simp only [hj, ite_true]
    rw [mul_comm _ (2 * (π : ℂ)), inv_mul_cancel_left₀ hπ]
  · have hj' : (D : ℤ) < |j| :=
      lt_of_not_ge fun h => hj (Finset.mem_Icc.mpr (abs_le.mp h))
    simp [hj, coeff_eq_zero_of_mem_trigPoly hF hj']

private theorem expMode_neg_pi_mul_coeff {F : ℝ → ℂ} (ε : ℕ)
    (hF : ∀ t, F (t + π) = (-1 : ℂ) ^ ε * F t) (k : ℤ) :
    expMode k (-π) * coeff k F = (-1 : ℂ) ^ ε * coeff k F := by
  have hsign : (-1 : ℂ) ^ ε * (-1 : ℂ) ^ ε = 1 := by
    rw [← pow_add, Even.neg_one_pow ⟨ε, rfl⟩]
  have hper : Function.Periodic F (2 * π) := by
    intro t
    rw [show t + 2 * π = (t + π) + π by ring, hF, hF, ← mul_assoc, hsign, one_mul]
  have hshift : (fun t => F (t + -π)) = (-1 : ℂ) ^ ε • F := by
    funext t
    have ht := hF (t + -π)
    rw [show (t + -π) + π = t by ring] at ht
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [ht, ← mul_assoc, hsign, one_mul]
  rw [← coeff_comp_add hper, hshift, coeff_smul]

/-- At fixed parity the normalized real angle value is holomorphic on the adjacent
half-plane and satisfies the cleared Tate identity in the convergence half-plane.
The two opposite quarter turns give inverse values on the common strip. -/
def KPRealLinearAngleInverseStatement : Prop :=
  ∀ (ε D : ℕ) (_hε : ε < 2) (F : ℝ → ℂ), F ∈ trigPoly D →
    (∀ t, F (t + π) = (-1 : ℂ) ^ ε * F t) →
    (∀ δ t : ℝ, DifferentiableOn ℂ (fun u => kpRealLinearAngleValue ε D δ F u t)
      {u | -1 < u.re}) ∧
    (∀ (δ t : ℝ) (u : ℂ), 0 < u.re →
      gammaReal.denominator (u + (ε : ℂ) + 1) * kpRealLinearAngleValue ε D δ F u t =
        gammaReal.denominator (u + (ε : ℂ)) *
          ∫ θ in Ioo 0 π, (Real.sin θ : ℂ) ^ (u - 1) * F (θ + (δ + t))) ∧
    ∀ (δ : ℝ) (u : ℂ), -1 < u.re → u.re < 1 →
      kpRealLinearAngleValue ε D (-π - δ) (kpRealLinearAngleValue ε D δ F u) (-u) = F

theorem kpRealLinearAngleInverse : KPRealLinearAngleInverseStatement := by
  intro ε D hε F hF hpar
  refine ⟨fun δ t u hu => ?_, ?_, ?_⟩
  · exact ((analyticAt_const (v := Complex.I ^ ε)).mul
      (analyticAt_rotationFourierMultiplier ε D F (δ + t) hu)).differentiableAt.differentiableWithinAt
  · intro δ t u hu
    rw [(angleIntegral_translate_eq_fourierMultiplier hF hε hpar hu (δ + t)).2]
    have hΓ : Complex.Gammaℝ (u + (ε : ℂ)) ≠ 0 :=
      Complex.Gammaℝ_ne_zero_of_re_pos (by
        simp only [Complex.add_re, Complex.natCast_re]
        linarith [Nat.cast_nonneg (α := ℝ) ε])
    have hΓ' : Complex.Gammaℝ (u + (ε : ℂ) + 1) ≠ 0 :=
      Complex.Gammaℝ_ne_zero_of_re_pos (by
        simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
        linarith [Nat.cast_nonneg (α := ℝ) ε])
    simp only [gammaReal, kpRealLinearAngleValue]
    field_simp [hΓ, hΓ']
  · intro δ u hl hr
    have hg : IsGenericParameter u (ε : ℤ) := by
      constructor <;> intro k hk <;>
        have h := congrArg Complex.re hk <;>
        simp only [Complex.add_re, Complex.neg_re, Complex.mul_re,
          Complex.natCast_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
          Complex.one_re, Int.cast_natCast] at h <;>
        linarith [Nat.cast_nonneg (α := ℝ) ε, Nat.cast_nonneg (α := ℝ) k]
    let G := kpRealLinearAngleValue ε D δ F u
    let H := kpRealLinearAngleValue ε D (-π - δ) G (-u)
    have hG : G ∈ trigPoly D := kpRealLinearAngleValue_mem_trigPoly ε D δ F u
    have hH : H ∈ trigPoly D := kpRealLinearAngleValue_mem_trigPoly ε D (-π - δ) G (-u)
    have hc (j : ℤ) : coeff j H = coeff j F := by
      dsimp only [H, G]
      rw [coeff_kpRealLinearAngleValue hG, coeff_kpRealLinearAngleValue hF]
      calc
        _ = (Complex.I ^ ε * Complex.I ^ ε) *
              (genericMultiplier u (ε : ℤ) j * genericMultiplier (-u) (ε : ℤ) j) *
              ((expMode j (-π - δ) * expMode j δ) * coeff j F) := by ring
        _ = _ := by
          rw [← expMode_add_angle, sub_add_cancel, expMode_neg_pi_mul_coeff ε hpar,
            genericMultiplier_mul_neg hg, mul_one, ← pow_add, ← two_mul, pow_mul,
            Complex.I_sq, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨ε, rfl⟩, one_mul]
    funext t
    change H t = F t
    rw [eq_sum_coeff_of_mem_trigPoly hH, eq_sum_coeff_of_mem_trigPoly hF]
    simp only [hc]

variable {E : Type*} [Group E]

/-- In degree one a holomorphic value satisfying the cotangent integral identity
is the normalized Fourier value on the rotation slice. -/
theorem eqOn_kpRealLinearAngleValue_of_cotan
    {ε D : ℕ} (hε : ε < 2) {k x a : ℝ → E} {δ : ℝ} {F M : ℂ → E → ℂ} {g : E}
    (hk : ∀ s t, k (s + t) = k s * k t)
    (hchart : ∀ θ ∈ Ioo 0 π, k (π / 2 + δ) * x (cotan θ) =
      x (-Real.cos θ * Real.sin θ) * (a (Real.log (Real.sin θ)) * k (θ + δ)))
    (hU : ∀ u t y, F u (x t * y) = F u y)
    (hA : ∀ u t y, F u (a t * y) = Complex.exp ((u + 1) * (t : ℂ)) * F u y)
    (hflat : ∀ u t, F u (k t * g) = F 0 (k t * g))
    (htrig : (fun t => F 0 (k t * g)) ∈ trigPoly D)
    (hpar : ∀ t, F 0 (k (t + π) * g) = (-1 : ℂ) ^ ε * F 0 (k t * g))
    (t : ℝ) (hM : DifferentiableOn ℂ (fun u => M u (k t * g)) {u | -1 < u.re})
    (hval : ∀ u : ℂ, 0 < u.re →
      gammaReal.denominator (u + (ε : ℂ) + 1) * M u (k t * g) =
        gammaReal.denominator (u + (ε : ℂ)) *
          ∫ y : ℝ, F u (k (π / 2 + δ) * x y * (k t * g))) :
    EqOn (fun u => M u (k t * g))
      (fun u => kpRealLinearAngleValue ε D δ (fun θ => F 0 (k θ * g)) u t) {u | -1 < u.re} := by
  obtain ⟨hhol, hspec, _⟩ := kpRealLinearAngleInverse ε D hε _ htrig hpar
  have hopen : IsOpen {u : ℂ | -1 < u.re} := isOpen_lt continuous_const Complex.continuous_re
  have hpre : IsPreconnected {u : ℂ | -1 < u.re} :=
    (convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear _).isPreconnected
  refine (hM.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
    ((hhol δ t).analyticOnNhd hopen) hpre (z₀ := 1) (by norm_num) ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (1 : ℂ) ∈ {u : ℂ | 0 < u.re} by norm_num)] with u hu
  have hΓ : gammaReal.denominator (u + (ε : ℂ) + 1) ≠ 0 :=
    inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (by
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
      change 0 < u.re at hu
      linarith [Nat.cast_nonneg (α := ℝ) ε]))
  apply mul_left_cancel₀ hΓ
  have hcot := realRankOneIntegral_eq_angleIntegral (fun θ => k (θ + δ)) x a F (k t * g)
    hchart hU hA (fun v θ => by simpa only [hk, mul_assoc] using hflat v (θ + δ + t)) u
  rw [hval u hu, hcot, hspec δ t u hu]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ _
  simp only [angleIntegrand, smul_eq_mul, ← mul_assoc, ← hk, add_assoc]

section AdelicParity

open NumberField KTheory Langlands.Archimedean Langlands.GeneralLinear Langlands.Global
open Langlands.Covering.GenuineAutomorphic Langlands.Global.HeckeFunctionalEquation
open scoped NNReal

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) 1) r) A) (c : ℤ)
  {v : NumberField.InfinitePlace K} (hv : v.IsReal)

local notation "E₁" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "P" => ArchimedeanPlaceModel.ofIsReal hv
local notation "Z" => kpPowerCenterPreimage D c

/-- In degree one the sign under an adjacent real half turn is the parity
of the root Hecke character at the place. -/
theorem kpRealLinearSliceParity
    [TopologicalSpace D.cocycle.Extension]
    (hA : ∀ a : A, a ^ (1 : ℕ) = 1) {i j : Fin r} (hij : j.val = i.val + 1)
    {ω : Z →* ℂˣ} {χ : HeckeCharacter K} (hχ : IsKPRootPowerHeckeCharacter D c ω i j χ)
    {σ : RationalGL K r →* E₁} (U : UnipotentLiftFamily p σ)
    {f : E₁ → ℂ} (hf : IsBorelInducedLaw p U Z (kpPowerCenterPreimage_le_borelPreimage D c) ω f)
    {k : ℝ → E₁} (hk : ∀ s t, k (s + t) = k s * k t)
    (hπ : p (k π) = (P).inclusion r (blockRotation r i π))
    (t : ℝ) (g : E₁) :
    f (k (t + π) * g) =
      (-1 : ℂ) ^ (realCompletionCharacterData hv (χ.infiniteComponent v)).parity.val * f (k t * g) := by
  let x : Ideles K := infiniteIdeleInclusion K v (-1)
  have hneg : (P).unitIdele.toMonoidHom (-1) = x :=
    congrArg (infiniteIdeleInclusion K v)
      (Units.map_neg_one (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm)
  let m := kpRootPowerElement D c hA i j x
  let d := realCompletionCharacterData hv (χ.infiniteComponent v)
  have hd : p (k π) = kpCorootMatrix i j x :=
    hπ.trans ((inclusion_realAngleHalfTurn hv hij).trans (congrArg (kpCorootMatrix i j) hneg))
  obtain ⟨b, hb⟩ := kpNumberFieldAdelicProjection_surjective D (kpSignMatrix K i)
  have hm : (m : E₁) = k π := by
    change kpRootPowerLift D (kpSignMatrix K i) (kpCorootMatrix i j x) = _
    rw [← hb, ← hd, kpRootPowerLift_eq D hA]
    simp
  have hp : p m = GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K)
      ((Pi.mulSingle i x * Pi.mulSingle j x⁻¹ : Fin r → Ideles K) ^ (1 : ℕ)) := by
    rw [hm, hd, kpCorootMatrix, MonoidHom.comp_apply, kpCorootTuple_apply, pow_one]
  have hx : ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) = 1 := by
    dsimp only [x]
    rw [IdeleAbsoluteValue.coe_full_infiniteIdeleInclusion, hv.mult_eq_one, pow_one]
    simp
  have hsign : (χ.onIdeles x : ℂ) = (-1 : ℂ) ^ d.parity.val := by
    rw [← hneg]
    change (d.character (-1) : ℂ) = _
    rw [d.character_eq]
    simp
  have hne : i ≠ j := by omega
  rw [add_comm t π, hk, mul_assoc, ← hm, hf.1 m (k t * g),
    ← hχ.onIdeles_eq D c hA, borelHalfModulus_of_map_eq_diagonal _ hp,
    prod_full_rpow_rootPower (PrimitiveAdelicHeight.borelRho r) hne, hsign, hx]
  simp [d]

end AdelicParity

end Langlands.KazhdanPatterson
