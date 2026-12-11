import Langlands.Representation.RealReductive.CartanRootAction
import Langlands.Representation.RealReductive.RegularCompactCartanAdjoint

noncomputable section

open scoped ContDiff

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}

variable (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)

private def denominatorFactor (c a : ℂ) : ℂ :=
  Complex.exp ((2 : ℂ)⁻¹ * a) - c⁻¹ * Complex.exp (-((2 : ℂ)⁻¹ * a))

/-- In the exponential coordinates based at `b`, the compact Cartan denominator with
the half sum of positive roots built into each factor. -/
def compactCartanDenominatorExp (b : R.cartanSubgroup 𝔱) (X : 𝔱) : ℂ :=
  ∏ β ∈ R.positiveRootsFinset h𝔱 hΔ, denominatorFactor (R.cartanRootCharacter 𝔱 β b) (β X)

/-- The exponential-coordinate denominator is the half-sum exponential
times the product of the usual root factors at `b * e`. -/
theorem compactCartanDenominatorExp_eq_exp_rho_mul_prod
    (b e : R.cartanSubgroup 𝔱) (X : 𝔱) (he : ((e : R.zeroGroup) : G) = R.exp X) :
    R.compactCartanDenominatorExp h𝔱 hΔ b X =
      Complex.exp (rho Δ X) * ∏ β ∈ R.positiveRootsFinset h𝔱 hΔ,
        (1 - (R.cartanRootCharacter 𝔱 β (b * e) : ℂ)⁻¹) := by
  let P := R.positiveRootsFinset h𝔱 hΔ
  have hrho : (∑ β ∈ P, (2 : ℂ)⁻¹ * β X) = rho Δ X := by
    rw [← Finset.mul_sum, ← LinearMap.sum_apply, R.sum_positiveRootsFinset_eq_two_rho h𝔱 hΔ]
    rw [two_nsmul, LinearMap.add_apply]
    ring
  unfold compactCartanDenominatorExp
  rw [← hrho, Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun β hβ => ?_
  have hroot := hΔ.isRoot R 𝔱 ((R.mem_positiveRootsFinset h𝔱 hΔ).mp hβ)
  rw [map_mul, Units.val_mul,
    cartanRootCharacter_eq_exp_of_coe_eq_exp h𝔱.isThetaStableCartan hroot X e he,
    mul_inv, ← Complex.exp_neg, denominatorFactor, mul_sub, mul_one]
  congr 1
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

/-- The denominator in exponential coordinates is smooth. -/
theorem contDiff_compactCartanDenominatorExp
    (b : R.cartanSubgroup 𝔱) {n : WithTop ℕ∞} :
    ContDiff ℝ n (R.compactCartanDenominatorExp h𝔱 hΔ b) := by
  unfold compactCartanDenominatorExp
  apply contDiff_prod
  intro β _
  let B : 𝔱 →L[ℝ] ℂ := (2 : ℂ)⁻¹ • β.toContinuousLinearMap
  let c : ℂ := R.cartanRootCharacter 𝔱 β b
  change ContDiff ℝ n (fun Y => Complex.exp (B Y) - c⁻¹ * Complex.exp (-(B Y)))
  exact B.contDiff.cexp.sub (contDiff_const.mul B.contDiff.neg.cexp)

/-- The denominator in exponential coordinates is nonzero at regular points. -/
theorem compactCartanDenominatorExp_ne_zero
    (b e : R.cartanSubgroup 𝔱) (X : 𝔱) (he : ((e : R.zeroGroup) : G) = R.exp X)
    (hreg : R.IsRegular ((b * e : R.cartanSubgroup 𝔱) : R.zeroGroup).val) :
    R.compactCartanDenominatorExp h𝔱 hΔ b X ≠ 0 := by
  rw [R.compactCartanDenominatorExp_eq_exp_rho_mul_prod h𝔱 hΔ b e X he]
  refine mul_ne_zero (Complex.exp_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun β hβ => ?_)
  have hroot := hΔ.isRoot R 𝔱 ((R.mem_positiveRootsFinset h𝔱 hΔ).mp hβ)
  have hne := R.cartanRootCharacter_ne_one_at_regular h𝔱.isThetaStableCartan hroot (b * e) hreg
  exact sub_ne_zero.mpr fun h => hne (inv_eq_one.mp h.symm)

private theorem hasFDerivAt_denominatorFactor (c : ℂ) (β : 𝔱 →ₗ[ℝ] ℂ) (X : 𝔱) :
    HasFDerivAt (fun Y => denominatorFactor c (β Y))
      ((Complex.exp ((2 : ℂ)⁻¹ * β X) + c⁻¹ * Complex.exp (-((2 : ℂ)⁻¹ * β X))) •
        ((2 : ℂ)⁻¹ • β.toContinuousLinearMap)) X := by
  let B : 𝔱 →L[ℝ] ℂ := (2 : ℂ)⁻¹ • β.toContinuousLinearMap
  have hp := (B.hasFDerivAt (x := X)).cexp
  have hn := ((-B).hasFDerivAt (x := X)).cexp.const_mul c⁻¹
  have h : HasFDerivAt (fun Y => Complex.exp (B Y) - c⁻¹ * Complex.exp (-(B Y)))
      ((Complex.exp (B X) + c⁻¹ * Complex.exp (-(B X))) • B) X := by
    refine (hp.sub hn).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro Y
    simp only [neg_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  exact h

private theorem denominatorFactor_derivative_coefficient (c a : ℂ)
    (hc : c ≠ 0) (ht : c * Complex.exp a ≠ 1) :
    Complex.exp ((2 : ℂ)⁻¹ * a) + c⁻¹ * Complex.exp (-((2 : ℂ)⁻¹ * a)) =
      denominatorFactor c a * ((c * Complex.exp a + 1) / (c * Complex.exp a - 1)) := by
  let E := Complex.exp ((2 : ℂ)⁻¹ * a)
  let F := c⁻¹ * Complex.exp (-((2 : ℂ)⁻¹ * a))
  let t := c * Complex.exp a
  have he : F * t = E := by
    calc
      F * t = (c⁻¹ * c) * (Complex.exp (-((2 : ℂ)⁻¹ * a)) * Complex.exp a) := by
        dsimp only [F, t]
        ring
      _ = E := by
        rw [inv_mul_cancel₀ hc, one_mul, ← Complex.exp_add]
        congr 1
        ring
  change E + F = (E - F) * ((t + 1) / (t - 1))
  rw [← he, ← mul_div_assoc, eq_div_iff (sub_ne_zero.mpr (show t ≠ 1 from ht))]
  ring

/-- The logarithmic differential in exponential coordinates. Each root contributes its
half root times `(t + 1) / (t - 1)`, where `t` is its character at the translated point. -/
theorem hasFDerivAt_compactCartanDenominatorExp
    (b e : R.cartanSubgroup 𝔱) (X : 𝔱) (he : ((e : R.zeroGroup) : G) = R.exp X)
    (hreg : R.IsRegular ((b * e : R.cartanSubgroup 𝔱) : R.zeroGroup).val) :
    HasFDerivAt (R.compactCartanDenominatorExp h𝔱 hΔ b)
      ((R.compactCartanDenominatorExp h𝔱 hΔ b X) • ∑ β ∈ R.positiveRootsFinset h𝔱 hΔ,
        (((R.cartanRootCharacter 𝔱 β (b * e) : ℂ) + 1) /
          ((R.cartanRootCharacter 𝔱 β (b * e) : ℂ) - 1)) •
            ((2 : ℂ)⁻¹ • β.toContinuousLinearMap)) X := by
  classical
  let P := R.positiveRootsFinset h𝔱 hΔ
  let c (β : 𝔱 →ₗ[ℝ] ℂ) : ℂ := R.cartanRootCharacter 𝔱 β b
  let t (β : 𝔱 →ₗ[ℝ] ℂ) : ℂ := R.cartanRootCharacter 𝔱 β (b * e)
  let f (β : 𝔱 →ₗ[ℝ] ℂ) (Y : 𝔱) := denominatorFactor (c β) (β Y)
  unfold compactCartanDenominatorExp
  refine (HasFDerivAt.finsetProd (u := P) (g := f)
    (fun β _ => R.hasFDerivAt_denominatorFactor (c β) β X)).congr_fderiv ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hroot := hΔ.isRoot R 𝔱 ((R.mem_positiveRootsFinset h𝔱 hΔ).mp hβ)
  have ht : t β = c β * Complex.exp (β X) := by
    dsimp only [t, c]
    rw [map_mul, Units.val_mul,
      cartanRootCharacter_eq_exp_of_coe_eq_exp h𝔱.isThetaStableCartan hroot X e he]
  have hne : t β ≠ 1 :=
    R.cartanRootCharacter_ne_one_at_regular h𝔱.isThetaStableCartan hroot (b * e) hreg
  rw [ht] at hne
  have ha := denominatorFactor_derivative_coefficient (c β) (β X) (Units.ne_zero _) hne
  rw [← ht] at ha
  apply ContinuousLinearMap.ext
  intro Y
  simp only [smul_apply, smul_eq_mul, ha]
  let k := (t β + 1) / (t β - 1)
  change (∏ j ∈ P.erase β, f j X) * (f β X * k * ((2 : ℂ)⁻¹ * β Y)) =
    (∏ j ∈ P, f j X) * (k * ((2 : ℂ)⁻¹ * β Y))
  rw [← Finset.prod_erase_mul P (fun j => f j X) hβ]
  ring

end Langlands.RealReductive.RealReductiveGroup
