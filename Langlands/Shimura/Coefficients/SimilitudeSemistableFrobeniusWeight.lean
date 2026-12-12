import Langlands.Cohomology.Weights.PowerDescent
import Langlands.Shimura.Coefficients.SimilitudeFrobeniusWeight
import Langlands.Shimura.Coefficients.SimilitudeSquareZeroPair
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-! # Frobenius weights with a pair of toric eigenspaces -/

noncomputable section

open scoped Classical TensorProduct

namespace Langlands.Shimura.AlgebraInvolution

open Cohomology.Weights Module.End Polynomial

section Projections

variable {K S A : Type} {V : Type*} [Field K] [Field S] [Algebra K S] [Ring A] [Algebra K A]
  [AddCommGroup V] [Module S V] {σ : AlgebraInvolution K A}

/-- The two idempotents of the square-zero pair act as the spectral projectors
for `a` and `d` relative to the eigenspaces of `T`. -/
def SquareZeroPair.HasEigenspaceProjections (b : SquareZeroPair (S := S) σ)
    (φ : S ⊗[K] A →ₐ[S] Module.End S V) (T : Module.End S V) (a d : S) : Prop :=
  (∀ t x, x ∈ T.eigenspace t → φ (b.upper * b.lower) x = if t = a then x else 0) ∧
  (∀ t x, x ∈ T.eigenspace t → φ (b.lower * b.upper) x = if t = d then x else 0)

end Projections

private theorem isWeilNumber_of_sq_eq_natCast {q : ℕ} {r : ℂ} (hr : r ^ 2 = (q : ℂ)) :
    IsWeilNumber q 1 r := by
  refine IsWeilNumber.of_pow (d := 2) (by decide) ?_
  rw [hr]
  have hrad : radius (q ^ 2) 1 = (q : ℝ) := by
    rw [radius, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
    norm_num
  simpa using (isWeilNumber_iff_algHom (Algebra.ofId ℚ ℂ) (q : ℚ) (q ^ 2) 1).2
    (fun τ => by simp [HasComplexWeight, hrad])

variable {K A W : Type} [Field K] [Infinite K] [Algebra K ℂ] [Ring A] [Algebra K A]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  {σ : AlgebraInvolution K A}

private theorem one_add_smul_apply_projector (p : Module.End ℂ V) (s : ℂ) (x : V)
    {b : Prop} (hp : p x = if b then x else 0) :
    (1 + (s - 1) • p) x = (if b then s else 1) • x := by
  rw [LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply, hp]
  split_ifs
  · calc
      x + (s - 1) • x = (1 + (s - 1)) • x := by rw [add_smul, one_smul]
      _ = s • x := by rw [show 1 + (s - 1) = s by ring]
  · simp

variable [FiniteDimensional ℂ V]

set_option maxHeartbeats 800000 in
/-- The toric eigenvalues `q` and `1` may be corrected by reciprocal scalars
when the corresponding upper square-zero point acts trivially. The
coefficient eigenvalues then have the Weil weight of the scalar character. -/
theorem AlgebraicRepresentation.isWeilNumber_of_hasEigenvalue_semistableSimilitude
    (ρ : σ.AlgebraicRepresentation W) {w : ℤ} (hw : ρ.HasRationalScalarWeight w)
    (φ : ℂ ⊗[K] A →ₐ[ℂ] Module.End ℂ V) (hφ : Function.Injective φ)
    (g : σ.Points ℂ) {q : ℕ} (hq : 1 < q)
    (hm : (Points.multiplier σ ℂ g : ℂ) = q)
    (hs : (φ (g.val.1 : ℂ ⊗[K] A)).IsSemisimple)
    (b : SquareZeroPair (S := ℂ) σ)
    (hb : b.HasEigenspaceProjections φ (φ (g.val.1 : ℂ ⊗[K] A)) q 1)
    (htriv : ρ.act ℂ (σ.squareZeroPoint b.upper b.upper_involution b.upper_square 1) = 1)
    (hweight : ∀ t, (φ (g.val.1 : ℂ ⊗[K] A)).HasEigenvalue t →
      t ≠ (q : ℂ) → t ≠ 1 → IsWeilNumber q 1 t)
    (z : ℂ) (hz : HasEigenvalue (ρ.act ℂ g).toLinearMap z) :
    IsWeilNumber q w z := by
  let T := φ (g.val.1 : ℂ ⊗[K] A)
  have hq1 : (q : ℂ) ≠ 1 := by exact_mod_cast (ne_of_gt hq)
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (one_pos.trans hq))
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (q : ℂ) zero_lt_two
  have hr0 : r ≠ 0 := fun h => hq0 (hr.symm.trans (by simp [h]))
  let u : ℂˣ := (Units.mk0 r hr0)⁻¹
  let c := b.idempotentPoint u
  let Tc := φ ((g * c).val.1 : ℂ ⊗[K] A)
  let f (t : ℂ) := if t = (q : ℂ) ∨ t = 1 then r else t
  have hcVal : (c.val.1 : ℂ ⊗[K] A) =
      (1 + (r⁻¹ - 1) • (b.upper * b.lower)) * (1 + (r - 1) • (b.lower * b.upper)) := by
    change ((b.idempotentPoint u).val.1 : ℂ ⊗[K] A) = _
    rw [SquareZeroPair.idempotentPoint, pairedIdempotentPoint_val, b.involution_idempotent]
    simp [u, Units.val_inv_eq_inv_val]
  have hTc : Tc = T * ((1 + (r⁻¹ - 1) • φ (b.upper * b.lower)) *
      (1 + (r - 1) • φ (b.lower * b.upper))) := by
    change φ ((g.val.1 : ℂ ⊗[K] A) * (c.val.1 : ℂ ⊗[K] A)) = _
    rw [hcVal]
    simp only [_root_.map_mul, _root_.map_add, _root_.map_one, map_smul, T]
  have ht (t : ℂ) (x : V) (hx : x ∈ T.eigenspace t) : Tc x = f t • x := by
    have hTx := mem_eigenspace_iff.mp hx
    have hP := one_add_smul_apply_projector _ r⁻¹ x (hb.1 t x hx)
    have hQ := one_add_smul_apply_projector _ r x (hb.2 t x hx)
    rw [hTc, mul_apply, mul_apply, hQ, LinearMap.map_smul, hP,
      LinearMap.map_smul, LinearMap.map_smul, hTx, smul_smul, smul_smul]
    rcases eq_or_ne t (q : ℂ) with rfl | htq
    · have hscale : r⁻¹ * (q : ℂ) = r := by
        rw [← hr, pow_two, ← mul_assoc, inv_mul_cancel₀ hr0, one_mul]
      simp [f, hq1, hscale]
    · rcases eq_or_ne t 1 with rfl | ht1 <;> simp [f, *]
  let p := Lagrange.interpolate (Finset.univ : Finset T.Eigenvalues)
    (fun i => (i : ℂ)) (fun i => f i)
  have hp (i : T.Eigenvalues) : p.eval (i : ℂ) = f i :=
    Lagrange.eval_interpolate_at_node (v := fun j : T.Eigenvalues => (j : ℂ))
      (fun j => f j) Subtype.val_injective.injOn (Finset.mem_univ i)
  have hpoly : Tc = aeval T p := by
    apply sub_eq_zero.mp
    apply LinearMap.ker_eq_top.mp
    rw [eq_top_iff, ← hs.iSup_eigenspace_eq_top, iSup_le_iff]
    intro t x hx
    by_cases h : T.HasEigenvalue t
    · have hval : p.eval t = f t := hp ⟨t, h⟩
      change Tc x - aeval T p x = 0
      rw [aeval_apply_of_mem_apply_eq_smul (mem_eigenspace_iff.mp hx), hval, ht t x hx, sub_self]
    · have hbot : T.eigenspace t = ⊥ := not_ne_iff.mp (mt hasEigenvalue_iff.mpr h)
      change x ∈ T.eigenspace t at hx
      rw [hbot] at hx
      have hx0 : x = 0 := by simpa using hx
      simp [hx0]
  have hTcWeight (y : ℂ) (hy : Tc.HasEigenvalue y) : IsWeilNumber q 1 y := by
    obtain ⟨x, _, hx0⟩ := hy.exists_hasEigenvector
    let : Nontrivial V := ⟨⟨x, 0, hx0⟩⟩
    obtain ⟨t, ht⟩ := T.exists_eigenvalue
    rw [hpoly, hasEigenvalue_iff_mem_spectrum,
      spectrum.map_polynomial_aeval_of_nonempty T p ⟨t, ht.mem_spectrum⟩] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    have hae : T.HasEigenvalue a := HasEigenvalue.of_mem_spectrum ha
    have hval : p.eval a = f a := hp ⟨a, hae⟩
    change IsWeilNumber q 1 (p.eval a)
    rw [hval]
    by_cases h : a = (q : ℂ) ∨ a = 1
    · simpa [f, h] using isWeilNumber_of_sq_eq_natCast hr
    · simpa [f, h] using hweight a hae (fun e => h (Or.inl e)) (fun e => h (Or.inr e))
  have hmc : Points.multiplier σ ℂ (g * c) = Points.multiplier σ ℂ g := by
    rw [_root_.map_mul]
    change Points.multiplier σ ℂ g * Points.multiplier σ ℂ (b.idempotentPoint u) = _
    rw [SquareZeroPair.idempotentPoint, pairedIdempotentPoint_multiplier, mul_one]
  have hact : ρ.act ℂ (g * c) = ρ.act ℂ g := by
    rw [_root_.map_mul, b.act_idempotentPoint_eq_one_of_act_upper_one ρ htriv u, mul_one]
  apply ρ.isWeilNumber_of_hasEigenvalue_similitude hw φ hφ (g * c) (one_pos.trans hq)
  · change (Points.multiplier σ ℂ (g * c) : ℂ) = q
    rw [hmc, hm]
  · change Tc.IsSemisimple
    rw [hpoly]
    exact hs.aeval p
  · exact hTcWeight
  · rw [hact]
    exact hz

end Langlands.Shimura.AlgebraInvolution
