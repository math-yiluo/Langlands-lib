import Langlands.Shimura.Coefficients.SimilitudeFrobeniusWeight
import Langlands.Shimura.Unitary.SimilitudeLieAlgebra
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # The Weil weight of a similitude multiplier -/

noncomputable section

open scoped TensorProduct
open Polynomial Module.End Langlands.Cohomology.Weights

namespace Langlands.Shimura.AlgebraInvolution

section Polynomial

variable {B : Type*} [Ring B] [Algebra ℂ B] (τ : AlgebraInvolution ℂ B)

private theorem apply_aeval (b : B) (P : ℂ[X]) : τ (aeval b P) = aeval (τ b) P := by
  let e : B →ₐ[ℂ] Bᵐᵒᵖ :=
    { toFun := fun x => MulOpposite.op (τ x)
      map_zero' := by simp
      map_one' := by simp
      map_add' x y := by simp
      map_mul' x y := by simp
      commutes' x := by simp }
  apply MulOpposite.op_injective
  change e (aeval b P) = _
  rw [← aeval_algHom_apply]
  change aeval (MulOpposite.op (τ b)) P = _
  rw [aeval_op_apply]

variable [FiniteDimensional ℂ B] [Nontrivial B]

set_option maxHeartbeats 1000000 in
/-- An annihilator of a similitude whose roots have Weil weight one gives
Weil weight two for the multiplier. -/
theorem isWeilNumber_multiplier_of_aeval
    (g : τ.similitudes) {P : ℂ[X]} (hP : aeval (g.val.1 : B) P = 0)
    {q : ℕ} (hq : 0 < q) (hroots : ∀ z, eval z P = 0 → IsWeilNumber q 1 z) :
    IsWeilNumber q 2 (τ.multiplier g : ℂ) := by
  let μ : B →ₐ[ℂ] Module.End ℂ B := Algebra.lmul ℂ B
  let a := (g.val.1 : B)
  let aInv := ((g.val.1⁻¹ : Bˣ) : B)
  let m := (τ.multiplier g : ℂ)
  have rootWeight (b : B) (hb : aeval b P = 0) (t : ℂ) {x : B}
      (hx : x ≠ 0) (he : b * x = t • x) : IsWeilNumber q 1 t := by
    have hF : aeval (μ b) P = 0 := by rw [aeval_algHom_apply, hb, map_zero]
    have hv : (μ b).HasEigenvector t x :=
      hasEigenvector_iff.mpr ⟨mem_eigenspace_iff.mpr he, hx⟩
    have hw := aeval_apply_of_hasEigenvector (p := P) hv
    rw [hF, LinearMap.zero_apply] at hw
    exact hroots t ((smul_eq_zero.mp hw.symm).resolve_right hx)
  obtain ⟨t, ht⟩ := (μ a).exists_eigenvalue
  obtain ⟨x, hx⟩ := ht.exists_hasEigenvector
  have hax : a * x = t • x := hx.apply_eq_smul
  have hxinv : x = t • (aInv * x) := calc
    x = aInv * (a * x) := by rw [← mul_assoc, show aInv * a = 1 from Units.inv_mul _, one_mul]
    _ = _ := by rw [hax, mul_smul_comm]
  have ht0 : t ≠ 0 := by
    intro h
    apply hx.2
    simpa [h] using hxinv
  have haInv : aInv * x = t⁻¹ • x := by
    nth_rw 2 [hxinv]
    rw [smul_smul, inv_mul_cancel₀ ht0, one_smul]
  have hτx : τ a * x = (m * t⁻¹) • x := by
    rw [τ.apply_of_mem_similitudes g]
    change (m • aInv) * x = _
    rw [smul_mul_assoc, haInv, smul_smul]
  have hτP : aeval (τ a) P = 0 := by rw [← τ.apply_aeval, hP, τ.apply_zero]
  have hmt := (rootWeight a hP t hx.2 hax).mul hq
    (rootWeight (τ a) hτP (m * t⁻¹) hx.2 hτx)
  simpa only [show (1 : ℤ) + 1 = 2 by decide, mul_left_comm t m t⁻¹,
    mul_inv_cancel₀ ht0, mul_one] using hmt

end Polynomial

section Representation

variable {K A W : Type} [Field K] [Infinite K] [Algebra K ℂ] [Ring A] [Algebra K A]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {σ : AlgebraInvolution K A}

set_option maxHeartbeats 1100000 in
/-- A weight-two multiplier suffices for the similitude weight calculation.
A central scalar of Weil weight zero rescales the multiplier to `q`. -/
theorem AlgebraicRepresentation.isWeilNumber_of_hasEigenvalue_similitude_of_multiplier_weight
    (ρ : σ.AlgebraicRepresentation W) {w : ℤ} (hw : ρ.HasRationalScalarWeight w)
    (φ : ℂ ⊗[K] A →ₐ[ℂ] Module.End ℂ V) (hφ : Function.Injective φ)
    (g : (σ.baseChange ℂ).similitudes) {q : ℕ} (hq : 0 < q)
    (hm : IsWeilNumber q 2 ((σ.baseChange ℂ).multiplier g : ℂ))
    (hs : (φ (g.val.1 : ℂ ⊗[K] A)).IsSemisimple)
    (hweight : ∀ z, (φ (g.val.1 : ℂ ⊗[K] A)).HasEigenvalue z → IsWeilNumber q 1 z)
    (z : ℂ) (hz : HasEigenvalue (ρ.act ℂ g).toLinearMap z) :
    IsWeilNumber q w z := by
  let τ := σ.baseChange ℂ
  let m := τ.multiplier g
  let c := (q : ℂ) * (m : ℂ)⁻¹
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hc : c ≠ 0 := mul_ne_zero hqC (inv_ne_zero m.ne_zero)
  have hqWeight : IsWeilNumber q 2 (q : ℂ) := by
    have h := (isWeilNumber_iff_algHom (Algebra.ofId ℚ ℂ) (q : ℚ) q 2).2
      (fun f => by norm_num [HasComplexWeight, radius])
    simpa using h
  have hcWeight : IsWeilNumber q 0 c := by
    simpa only [c, show (2 : ℤ) + 2 * (-1) = 0 by decide, zpow_neg_one]
      using hqWeight.mul hq (hm.zpow (-1))
  obtain ⟨s, hs2⟩ := IsAlgClosed.exists_pow_nat_eq c (n := 2) (by decide)
  have hs0 : s ≠ 0 := fun h => hc (by simpa [h] using hs2.symm)
  let u := Units.mk0 s hs0
  let b := τ.scalarSimilitude u * g
  have hsWeight : IsWeilNumber q 0 s := by
    apply IsWeilNumber.of_pow (d := 2) (by decide)
    rw [hs2]
    exact ⟨hcWeight.1, fun t ht => by
      simpa only [HasComplexWeight, radius, Int.cast_zero, zero_div, Real.rpow_zero]
        using hcWeight.2 t ht⟩
  have hb : (τ.multiplier b : ℂ) = q := by
    rw [show b = τ.scalarSimilitude u * g from rfl, _root_.map_mul,
      τ.multiplier_scalarSimilitude, Units.val_mul, Units.val_pow_eq_pow_val]
    change s ^ 2 * (m : ℂ) = _
    rw [hs2, show c = (q : ℂ) * (m : ℂ)⁻¹ from rfl, mul_assoc,
      inv_mul_cancel₀ m.ne_zero, mul_one]
  let T := φ (g.val.1 : ℂ ⊗[K] A)
  have hT : φ (b.val.1 : ℂ ⊗[K] A) = s • T := by
    change φ (algebraMap ℂ (ℂ ⊗[K] A) s * (g.val.1 : ℂ ⊗[K] A)) = _
    rw [← Algebra.smul_def, _root_.map_smul]
  have hbs : (φ (b.val.1 : ℂ ⊗[K] A)).IsSemisimple := by
    rw [hT]
    exact IsSemisimple_smul s hs
  have hbWeight (t : ℂ) (ht : (φ (b.val.1 : ℂ ⊗[K] A)).HasEigenvalue t) :
      IsWeilNumber q 1 t := by
    rw [hT] at ht
    obtain ⟨x, hx⟩ := ht.exists_hasEigenvector
    have htx : s • T x = t • x := hx.apply_eq_smul
    have ht' : T.HasEigenvalue (s⁻¹ * t) := hasEigenvalue_of_hasEigenvector
      (hasEigenvector_iff.mpr ⟨mem_eigenspace_iff.mpr (by
        calc
          T x = s⁻¹ • (s • T x) := by rw [smul_smul, inv_mul_cancel₀ hs0, one_smul]
          _ = (s⁻¹ * t) • x := by rw [htx, smul_smul]), hx.2⟩)
    have h := hsWeight.mul hq (hweight (s⁻¹ * t) ht')
    simpa only [zero_add, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul] using h
  obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
  have hbz : HasEigenvalue (ρ.act ℂ b).toLinearMap (s ^ w * z) := by
    refine hasEigenvalue_of_hasEigenvector
      (hasEigenvector_iff.mpr ⟨mem_eigenspace_iff.mpr ?_, hx.2⟩)
    let d : σ.Points ℂ := τ.scalarSimilitude u
    let a : σ.Points ℂ := g
    change ρ.act ℂ (d * a) x = _
    rw [_root_.map_mul (ρ.act ℂ) d a]
    change ρ.act ℂ d (ρ.act ℂ a x) = _
    have hscalar : ∀ y, ρ.act ℂ d y = (s ^ w) • y := by
      intro y
      change ρ.act ℂ ((σ.baseChange ℂ).scalarSimilitude u) y = ((u : ℂ) ^ w) • y
      rw [ρ.act_scalarSimilitude_of_rationalAction w hw u y, Units.val_zpow_eq_zpow_val]
    rw [hscalar, show ρ.act ℂ a x = z • x from hx.apply_eq_smul, smul_smul]
  have hzWeight := ρ.isWeilNumber_of_hasEigenvalue_similitude hw φ hφ b hq hb hbs
    hbWeight (s ^ w * z) hbz
  have hUnscale := ((hsWeight.zpow w).zpow (-1)).mul hq hzWeight
  simpa only [zero_mul, zero_add, zpow_neg_one, ← mul_assoc,
    inv_mul_cancel₀ (zpow_ne_zero w hs0), one_mul] using hUnscale

end Representation

end Langlands.Shimura.AlgebraInvolution
