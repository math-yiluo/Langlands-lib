import Langlands.Shimura.Coefficients.AlgebraicScalarWeight
import Langlands.Shimura.Coefficients.SimilitudePairedIdempotentWeight
import Langlands.Shimura.Coefficients.SimilitudeSpectralFactorization

/-! # Weil weights in algebraic representations of similitudes -/

noncomputable section

open scoped TensorProduct

namespace Langlands.Shimura.AlgebraInvolution

open Cohomology.Weights

private theorem isWeilNumber_natCast (q : ℕ) : IsWeilNumber q 2 (q : ℂ) := by
  have h := (isWeilNumber_iff_algHom (Algebra.ofId ℚ ℂ) (q : ℚ) q 2).2
    (fun τ => by norm_num [HasComplexWeight, radius])
  simpa using h

private theorem isWeilNumber_pow_card {q d : ℕ} {w : ℤ} {z : ℂ}
    (h : IsWeilNumber q ((d : ℤ) * w) z) : IsWeilNumber (q ^ d) w z := by
  refine ⟨h.1, fun t ht => ?_⟩
  have hw := h.2 t ht
  unfold HasComplexWeight radius at *
  rw [Int.cast_mul, Int.cast_natCast, mul_div_assoc, Real.rpow_natCast_mul (Nat.cast_nonneg q)] at hw
  simpa only [Nat.cast_pow] using hw

variable {K A W : Type} [Field K] [Infinite K] [Algebra K ℂ] [Ring A] [Algebra K A]
variable [AddCommGroup W] [Module K W] [FiniteDimensional K W]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {σ : AlgebraInvolution K A}

set_option maxHeartbeats 800000 in
/-- If a complex similitude has multiplier `q` and acts semisimply with Weil
eigenvalues of weight one in a faithful module for the underlying algebra,
its eigenvalues in an algebraic representation of scalar weight `w` have
Weil weight `w` for `q`. -/
theorem AlgebraicRepresentation.isWeilNumber_of_hasEigenvalue_similitude
    (ρ : σ.AlgebraicRepresentation W) {w : ℤ} (hw : ρ.HasRationalScalarWeight w)
    (φ : ℂ ⊗[K] A →ₐ[ℂ] Module.End ℂ V) (hφ : Function.Injective φ)
    (g : (σ.baseChange ℂ).similitudes) {q : ℕ} (hq : 0 < q)
    (hm : ((σ.baseChange ℂ).multiplier g : ℂ) = q)
    (hs : (φ (g.val.1 : ℂ ⊗[K] A)).IsSemisimple)
    (hweight : ∀ z, (φ (g.val.1 : ℂ ⊗[K] A)).HasEigenvalue z → IsWeilNumber q 1 z)
    (z : ℂ) (hz : Module.End.HasEigenvalue (ρ.act ℂ g).toLinearMap z) :
    IsWeilNumber q w z := by
  let τ := σ.baseChange ℂ
  let m := τ.multiplier g
  let b := τ.multiplierOneNormalization g
  let α : τ.similitudes →* Module.End ℂ (ℂ ⊗[K] W) :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (ρ.act ℂ)
  have hmWeight : IsWeilNumber q 2 (m : ℂ) := by
    change IsWeilNumber q 2 (τ.multiplier g : ℂ)
    rw [hm]
    exact isWeilNumber_natCast q
  obtain ⟨P, hP, hPQ, u, hu, hcomm, hprod⟩ := σ.exists_pairedIdempotentFactorization φ hφ g hs
  let C i : τ.similitudes := σ.pairedIdempotentPoint (P i) (hP i) (hPQ i) (u i)
  have hzero (y : ℂ) (hy : (α (b ^ 2)).HasEigenvalue y) : IsWeilNumber q 0 y := by
    refine hasWeilEigenvalues_of_mem_closure α hq (S := Set.range C) ?_ ?_ hprod y hy
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact hcomm i j
    · rintro _ ⟨i, rfl⟩ y hy
      apply ρ.isWeilNumber_of_hasEigenvalue_pairedIdempotentPoint (P i) (hP i) (hPQ i) hq
        (t := u i) _ hy
      apply mem_weilWeightZeroUnits.mpr
      rw [hu]
      let t : ℂ := (i : ℂ)
      change IsWeilNumber q 0 (t ^ 2 * (m : ℂ)⁻¹)
      have hi := (hweight t i.property).zpow 2
      have hInv := hmWeight.zpow (-1)
      simpa only [show (1 : ℤ) * 2 + 2 * (-1) = 0 by decide, zpow_ofNat, zpow_neg_one]
        using hi.mul hq hInv
  have hFourth : g ^ 4 = τ.scalarSimilitude (m ^ 2) * b ^ 2 := by
    change g ^ 4 = τ.scalarSimilitude (m ^ 2) * (τ.scalarSimilitude m⁻¹ * g ^ 2) ^ 2
    rw [(τ.scalarSimilitude_commute m⁻¹ (g ^ 2)).mul_pow, ← map_pow τ.scalarSimilitude m⁻¹ 2, ← mul_assoc,
      ← _root_.map_mul, ← mul_pow, mul_inv_cancel, one_pow, _root_.map_one, one_mul, ← pow_mul]
  refine hasWeilEigenvalues_of_pow (α g) (d := 4) (by decide) ?_ z hz
  intro y hy
  rw [← map_pow α, hFourth, _root_.map_mul] at hy
  obtain ⟨x, hx, hx0⟩ := hy.exists_hasEigenvector
  let c : ℂˣ := (m ^ 2) ^ w
  have hc : IsWeilNumber q (4 * w) (c : ℂ) := by
    simpa [c, Units.val_zpow_eq_zpow_val] using (hmWeight.zpow 2).zpow w
  have hscalar (v : ℂ ⊗[K] W) : α (τ.scalarSimilitude (m ^ 2)) v = (c : ℂ) • v :=
    ρ.act_scalarSimilitude_of_rationalAction w hw (m ^ 2) v
  have hx' := Module.End.mem_eigenspace_iff.mp hx
  rw [Module.End.mul_apply, hscalar] at hx'
  have hey : (α (b ^ 2)).HasEigenvalue ((c : ℂ)⁻¹ * y) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr ?_, hx0⟩
    calc
      α (b ^ 2) x = (c : ℂ)⁻¹ • ((c : ℂ) • α (b ^ 2) x) := by
        rw [smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul]
      _ = ((c : ℂ)⁻¹ * y) • x := by rw [hx', smul_smul]
  have hyWeight := hc.mul hq (hzero _ hey)
  rw [add_zero, ← mul_assoc, mul_inv_cancel₀ c.ne_zero, one_mul] at hyWeight
  exact isWeilNumber_pow_card (d := 4) hyWeight

end Langlands.Shimura.AlgebraInvolution
