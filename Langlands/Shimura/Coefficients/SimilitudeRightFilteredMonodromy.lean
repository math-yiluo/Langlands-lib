import Langlands.Shimura.Coefficients.SimilitudeFilteredMonodromy

/-! # Filtered monodromy in a right regular frame -/

noncomputable section

open Module.End
open scoped TensorProduct

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.LinearAlgebra Langlands.AbelianScheme

variable {V D Y : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup D] [Module ℂ D] [AddCommGroup Y] [Module ℂ Y]
variable {K A W : Type} [Field K] [Infinite K] [Algebra K ℂ] [Ring A] [Algebra K A]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] {σ : AlgebraInvolution K A}

local notation "B" => ℂ ⊗[K] A

open Cohomology.Weights

/-- The similitude with underlying element the adjoint of the given element. -/
def adjointPoint (g : σ.Points ℂ) : σ.Points ℂ :=
  let s : σ.Points ℂ := (σ.baseChange ℂ).scalarSimilitude (Points.multiplier σ ℂ g)
  s * g⁻¹

omit [Infinite K] in
theorem adjointPoint_multiplier (g : σ.Points ℂ) :
    Points.multiplier σ ℂ (adjointPoint g) = Points.multiplier σ ℂ g := by
  let τ := σ.baseChange ℂ
  let b : τ.similitudes := g
  change τ.multiplier (τ.scalarSimilitude (τ.multiplier b) * b⁻¹) = τ.multiplier b
  rw [_root_.map_mul, multiplier_scalarSimilitude, map_inv, pow_two, mul_assoc,
    mul_inv_cancel, mul_one]

omit [Infinite K] in
theorem adjointPoint_val (g : σ.Points ℂ) :
    ((adjointPoint g).val.1 : B) = σ.baseChange ℂ (g.val.1 : B) := by
  let τ := σ.baseChange ℂ
  let u := τ.underlyingUnit g
  let m := Points.multiplier σ ℂ g
  have h := (τ.mem_similitudes_iff g.val).mp g.property
  change (u : B) * τ (u : B) = algebraMap ℂ B (m : ℂ) at h
  change algebraMap ℂ B (m : ℂ) * (↑u⁻¹ : B) = τ (u : B)
  rw [Algebra.commutes, ← h, ← mul_assoc, Units.inv_mul, one_mul]

omit [FiniteDimensional K W] in
private theorem weight_of_adjoint (ρ : σ.AlgebraicRepresentation W) {w : ℤ}
    (hw : ρ.HasRationalScalarWeight w) (g : σ.Points ℂ) {q : ℕ} (hq : 1 < q)
    (hm : (Points.multiplier σ ℂ g : ℂ) = q)
    (h : ∀ t, HasEigenvalue (ρ.act ℂ (adjointPoint g)).toLinearMap t → Cohomology.Weights.IsWeilNumber q w t)
    (z : ℂ) (hz : HasEigenvalue (ρ.act ℂ g).toLinearMap z) : Cohomology.Weights.IsWeilNumber q w z := by
  obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
  have hxz : ρ.act ℂ g x = z • x := hx.apply_eq_smul
  have hz0 : z ≠ 0 := by
    intro h0
    apply hx.2
    apply (ρ.act ℂ g).injective
    rw [hxz, h0, zero_smul, _root_.map_zero]
  have he : ρ.act ℂ (adjointPoint g) x = ((q : ℂ) ^ w * z⁻¹) • x := by
    have ha : adjointPoint g * g = (σ.baseChange ℂ).scalarSimilitude
        (Points.multiplier σ ℂ g) := by
      let s : σ.Points ℂ := (σ.baseChange ℂ).scalarSimilitude (Points.multiplier σ ℂ g)
      exact inv_mul_cancel_right s g
    have hb : ρ.act ℂ (adjointPoint g) (ρ.act ℂ g x) = (q : ℂ) ^ w • x := by
      change (ρ.act ℂ (adjointPoint g) * ρ.act ℂ g) x = _
      rw [← _root_.map_mul, ha, ρ.act_scalarSimilitude_of_rationalAction w hw,
        Units.val_zpow_eq_zpow_val, hm]
    rw [hxz, map_smul] at hb
    apply smul_right_injective _ hz0
    dsimp only
    rw [hb, smul_smul, mul_left_comm, mul_inv_cancel₀ hz0, mul_one]
  have ht := h _ (hasEigenvalue_of_hasEigenvector
    (hasEigenvector_iff.mpr ⟨mem_eigenspace_iff.mpr he, hx.2⟩))
  have hq' : Cohomology.Weights.IsWeilNumber q 2 (q : ℂ) := by
    simpa using (isWeilNumber_iff_algHom (Algebra.ofId ℚ ℂ) (q : ℚ) q 2).2
      (fun τ => by norm_num [HasComplexWeight, radius])
  have hqn : (q : ℂ) ≠ 0 := hm ▸ (Points.multiplier σ ℂ g).ne_zero
  have hwt := (hq'.zpow w).mul (by omega) (ht.zpow (-1))
  rw [show 2 * w + w * (-1) = w by ring, zpow_neg_one, mul_inv_rev, inv_inv,
    mul_left_comm, mul_inv_cancel₀ (zpow_ne_zero _ hqn), mul_one] at hwt
  exact hwt

set_option maxHeartbeats 800000 in
/-- A right regular frame transfers the filtered criterion to a coefficient
representation of the original similitude. -/
theorem AlgebraicRepresentation.isWeilNumber_of_rightFilteredMonodromy [IsSemisimpleRing B]
    (ρ : σ.AlgebraicRepresentation W) {w : ℤ} (hw : ρ.HasRationalScalarWeight w)
    (c : B ≃ₗ[ℂ] V) (g h : σ.Points ℂ) {q : ℕ} (hq : 1 < q)
    (hm : (Points.multiplier σ ℂ g : ℂ) = q)
    (hmh : Points.multiplier σ ℂ h = 1) (htriv : ρ.act ℂ h = 1)
    {T H : Module.End ℂ V} {U : Module.End ℂ Y} {e : Y →ₗ[ℂ] V} {i : D →ₗ[ℂ] Y}
    (hg : ∀ x, T (c x) = c (x * (g.val.1 : B)))
    (hh : ∀ x, H (c x) = c (x * (h.val.1 : B)))
    (hf : HasFilteredMonodromy q T (H - 1) U e i)
    (z : ℂ) (hz : HasEigenvalue (ρ.act ℂ g).toLinearMap z) : Cohomology.Weights.IsWeilNumber q w z := by
  let τ := σ.baseChange ℂ
  let a : B ≃ₗ[ℂ] B :=
    { τ.linear with
      invFun := τ.linear
      left_inv := τ.involutive
      right_inv := τ.involutive }
  let d := a.trans c
  let φ := (d.conjAlgEquiv ℂ).toAlgHom.comp (Algebra.lmul ℂ B)
  have hφ : Function.Injective φ := (d.conjAlgEquiv ℂ).injective.comp (Algebra.lmul_injective ..)
  have hact (b : σ.Points ℂ) (S : Module.End ℂ V)
      (hs : ∀ x, S (c x) = c (x * (b.val.1 : B))) : φ ((adjointPoint b).val.1 : B) = S := by
    ext v
    obtain ⟨x, rfl⟩ := d.surjective v
    change d (((adjointPoint b).val.1 : B) * d.symm (d x)) = S (c (τ x))
    rw [d.symm_apply_apply, adjointPoint_val, hs]
    change c (τ (τ (b.val.1 : B) * x)) = _
    rw [apply_mul, apply_apply]
  have htriv' : ρ.act ℂ (adjointPoint h) = 1 := by
    have he : adjointPoint h = h⁻¹ := by
      dsimp only [adjointPoint]
      rw [hmh, _root_.map_one]
      exact one_mul h⁻¹
    rw [he, map_inv, htriv, inv_one]
  refine weight_of_adjoint ρ hw g hq hm ?_ z hz
  refine ρ.isWeilNumber_of_filteredMonodromy hw φ hφ (adjointPoint g) (adjointPoint h)
    hq (by rw [adjointPoint_multiplier, hm]) ((adjointPoint_multiplier h).trans hmh)
    htriv' (U := U) (e := e) (i := i) ?_
  rw [hact g T hg, hact h H hh]
  exact hf

end Langlands.Shimura.AlgebraInvolution
