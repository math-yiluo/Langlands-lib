import Langlands.Covering.KazhdanPatterson.KPStarPullbackTest

/-! # The determinant of the power map in right translation coordinates -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands

variable {F : Type} [Field F] {r n : ℕ}

/-- The linear term of the power map in right translation coordinates. -/
def kpPowerLinearTerm (n : ℕ) (x : GeneralLinear r F) :
    Module.End F (Matrix (Fin r) (Fin r) F) :=
  ∑ i ∈ Finset.range n, linearAdjoint x ^ i

theorem kpLinearAdjoint_pow (x : GeneralLinear r F) (i : ℕ) :
    linearAdjoint (x ^ i) = linearAdjoint x ^ i := by
  induction i with
  | zero =>
    rw [pow_zero, pow_zero]
    apply LinearMap.ext
    intro X
    simp [linearAdjoint_apply]
  | succ i ih =>
    rw [pow_succ, pow_succ, ← ih]
    apply LinearMap.ext
    intro X
    simp only [Module.End.mul_apply, linearAdjoint_apply, Units.val_mul, mul_inv_rev, mul_assoc]

private theorem det_defect_ratio {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (d b L : Module.End F V) (hd : IsCompl d.ker d.range) (hb : IsCompl b.ker b.range)
    (hker : Module.finrank F d.ker = Module.finrank F b.ker)
    (hL : L * d = b) (hL' : d * L = b) (a : F) (ha : ∀ v ∈ d.ker, L v = a • v) :
    L.det * (d.ker.projection d.range hd - d).det =
      a ^ Module.finrank F b.ker * (b.ker.projection b.range hb - b).det := by
  have hk : d.ker = b.ker := by
    refine Submodule.eq_of_le_of_finrank_le ?_ hker.ge
    intro v hv
    rw [LinearMap.mem_ker, ← hL, Module.End.mul_apply, LinearMap.mem_ker.mp hv, map_zero]
  have hr : b.range ≤ d.range := by
    rintro _ ⟨v, rfl⟩
    exact ⟨L v, DFunLike.congr_fun hL' v⟩
  let e := Submodule.prodEquivOfIsCompl b.ker b.range hb
  let s := (a • (LinearMap.id : Module.End F b.ker)).prodMap (LinearMap.id : Module.End F b.range)
  have hdet : (e.conj s).det = a ^ Module.finrank F b.ker := by
    have he := LinearMap.det_conj s e
    rw [← LinearMap.comp_assoc, ← LinearEquiv.conj_apply] at he
    rw [he, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id,
      mul_one, mul_one]
  have hm : L * (d.ker.projection d.range hd - d) =
      (b.ker.projection b.range hb - b) * e.conj s := by
    rw [mul_sub, hL]
    apply LinearMap.ext
    intro v
    obtain ⟨⟨p, q⟩, rfl⟩ := e.surjective v
    have hp : p.val ∈ d.ker := hk.symm ▸ p.property
    have hq : q.val ∈ d.range := hr q.property
    have hzero : b p.val = 0 := LinearMap.mem_ker.mp p.property
    have hs : e.conj s (e (p, q)) = a • p.val + q.val := by
      change e (s (e.symm (e (p, q)))) = _
      rw [e.symm_apply_apply]
      rfl
    rw [Module.End.mul_apply, hs]
    change (L * d.ker.projection d.range hd - b) (p.val + q.val) = _
    rw [LinearMap.sub_apply, Module.End.mul_apply, map_add,
      Submodule.projection_apply_of_mem_left hd hp, Submodule.projection_apply_of_mem_right hd hq,
      add_zero, ha _ hp, map_add, hzero, zero_add, LinearMap.sub_apply, map_add,
      map_smul, Submodule.projection_apply_left, Submodule.projection_apply_right, add_zero,
      map_add, map_smul, hzero, smul_zero, zero_add]
  have h := congrArg LinearMap.det hm
  rw [map_mul, map_mul, hdet, mul_comm _ (a ^ _)] at h
  exact h

/-- Multiplying the determinant of the sum of adjoint powers by the Weyl
discriminant at the root gives the discriminant at its power times the exponent
raised to the rank. -/
def KPRegularPowerJacobianStatement : Prop :=
  ∀ {F : Type} [Field F] {r n : ℕ} (x : GeneralLinear r F), IsRegularSemisimple (x ^ n) →
    (kpPowerLinearTerm n x).det * weylDiscriminant x = (n : F) ^ r * weylDiscriminant (x ^ n)

theorem kpRegularPowerJacobian : KPRegularPowerJacobianStatement := by
  intro F _ r n x hx
  have h := kpRegular_of_regular_pow hx
  have hL : kpPowerLinearTerm n x * adjointDefect x = adjointDefect (x ^ n) := by
    unfold adjointDefect
    rw [kpLinearAdjoint_pow]
    exact geom_sum_mul _ _
  have hL' : adjointDefect x * kpPowerLinearTerm n x = adjointDefect (x ^ n) := by
    unfold adjointDefect
    rw [kpLinearAdjoint_pow]
    exact mul_geom_sum _ _
  have hker : Module.finrank F (adjointDefect x).ker = Module.finrank F (adjointDefect (x ^ n)).ker :=
    (finrank_ker_adjointDefect x h).trans (finrank_ker_adjointDefect _ hx).symm
  have ha (v) (hv : v ∈ (adjointDefect x).ker) : kpPowerLinearTerm n x v = (n : F) • v := by
    have he : linearAdjoint x v = v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
    have hp (i : ℕ) : (linearAdjoint x ^ i) v = v := by
      induction i with
      | zero => rw [pow_zero]; rfl
      | succ i ih => rw [pow_succ, Module.End.mul_apply, he, ih]
    simp [kpPowerLinearTerm, LinearMap.sum_apply, hp, Nat.cast_smul_eq_nsmul]
  have he := det_defect_ratio _ _ _ (isCompl_ker_range_adjointDefect x h)
    (isCompl_ker_range_adjointDefect _ hx) hker hL hL' (n : F) ha
  rw [(det_ordinaryWeylDifferential x h).2, (det_ordinaryWeylDifferential _ hx).2,
    finrank_ker_adjointDefect _ hx] at he
  exact he

/-- The linear term is invertible when the exponent is nonzero in the field. -/
theorem isUnit_det_kpPowerLinearTerm (hn : (n : F) ≠ 0) {x : GeneralLinear r F}
    (hx : IsRegularSemisimple (x ^ n)) : IsUnit (kpPowerLinearTerm n x).det := by
  have hd := det_ordinaryWeylDifferential _ hx
  have hu : IsUnit (weylDiscriminant (x ^ n)) := hd.2 ▸ hd.1
  have hm := (isUnit_iff_ne_zero.mpr hn).pow r |>.mul hu
  rw [← kpRegularPowerJacobian x hx] at hm
  exact isUnit_of_mul_isUnit_left hm

end Langlands.KazhdanPatterson
