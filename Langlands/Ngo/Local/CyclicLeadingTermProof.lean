import Langlands.Ngo.Local.CyclicLeadingTerm
import Mathlib.Algebra.Module.Projective
import Mathlib.Tactic.Abel

/-! # Detection of the cocharacter class by a cyclic norm -/

noncomputable section

namespace Langlands.Ngo.Local

open Multiplicative

universe u v

variable {X : Type u} [AddCommGroup X] {s : Module.End ℤ X} {n : ℕ}

private theorem weight_mul (s : Module.End ℤ X) (n : ℕ) :
    cyclicWeight s n * (s - 1) = cyclicSum s n + (s ^ n - 1) - n • s ^ n := by
  unfold cyclicWeight cyclicSum
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, neg_add, add_mul, ih,
      neg_mul, smul_mul_assoc, mul_sub, mul_one, ← pow_succ, smul_sub, succ_nsmul]
    abel

private theorem weight_comm (s : Module.End ℤ X) (n : ℕ) :
    s * cyclicWeight s n = cyclicWeight s n * s := by
  unfold cyclicWeight
  rw [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← pow_succ, ← pow_succ']

theorem cyclicSum_act (hs : s ^ n = 1) (x : X) : cyclicSum s n (s x) = cyclicSum s n x := by
  have h : cyclicSum s n * (s - 1) = 0 := (geom_sum_mul s n).trans (sub_eq_zero.mpr hs)
  have hh := LinearMap.congr_fun h x
  simpa [Module.End.mul_apply, sub_eq_zero] using hh

theorem act_cyclicSum (hs : s ^ n = 1) (x : X) : s (cyclicSum s n x) = cyclicSum s n x := by
  have h : (s - 1) * cyclicSum s n = 0 := (mul_geom_sum s n).trans (sub_eq_zero.mpr hs)
  have hh := LinearMap.congr_fun h x
  simpa [Module.End.mul_apply, sub_eq_zero] using hh

theorem cyclicWeight_sub (hs : s ^ n = 1) (x : X) :
    cyclicWeight s n (s x - x) = cyclicSum s n x - n • x := by
  have h := LinearMap.congr_fun (weight_mul s n) x
  rw [hs, sub_self, add_zero] at h
  exact h

theorem act_cyclicWeight_sub (hs : s ^ n = 1) (x : X) :
    s (cyclicWeight s n x) - cyclicWeight s n x = cyclicSum s n x - n • x := by
  have h : s (cyclicWeight s n x) = cyclicWeight s n (s x) := LinearMap.congr_fun (weight_comm s n) x
  rw [h, ← map_sub, cyclicWeight_sub hs]

variable [Module.Free ℤ X] [Module.Finite ℤ X]

/-- Split the quotient by the kernel of `N`, then lift through the image of `f`. -/
private theorem lift_kernel {B : Type*} [AddCommGroup B] (N : Module.End ℤ X)
    (f : ℤ →ₗ[ℤ] B) (a : X →ₗ[ℤ] B) (h : ∀ x, N x = 0 → ∃ m, f m = a x) :
    ∃ d : X →ₗ[ℤ] ℤ, ∀ x, N x = 0 → f (d x) = a x := by
  obtain ⟨i, hi⟩ := N.rangeRestrict.exists_rightInverse_of_surjective N.range_rangeRestrict
  let p : Module.End ℤ X := LinearMap.id - i.comp N.rangeRestrict
  have hp (x : X) : N (p x) = 0 := by
    have he : N (i (N.rangeRestrict x)) = N x :=
      congrArg Subtype.val (LinearMap.congr_fun hi (N.rangeRestrict x))
    exact (map_sub N x _).trans (sub_eq_zero.mpr he.symm)
  let b := (a.comp p).codRestrict f.range (fun x => h _ (hp x))
  obtain ⟨d, hd⟩ := Module.projective_lifting_property f.rangeRestrict b
    (LinearMap.range_eq_top.mp f.range_rangeRestrict)
  refine ⟨d, fun x hx => ?_⟩
  have he : f (d x) = a (p x) := congrArg Subtype.val (LinearMap.congr_fun hd x)
  have h0 : N.rangeRestrict x = 0 := Subtype.ext hx
  simpa [p, h0] using he

private theorem lift_integer (N : Module.End ℤ X) (a : X →ₗ[ℤ] ℤ)
    (h : ∀ x, N x = 0 → (n : ℤ) ∣ a x) :
    ∃ d : X →ₗ[ℤ] ℤ, ∀ x, N x = 0 → (n : ℤ) * d x = a x := by
  apply lift_kernel N ((n : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) a
  intro x hx
  obtain ⟨m, hm⟩ := h x hx
  exact ⟨m, hm.symm⟩

private theorem lift_exponent {K : Type v} [Field K] [NeZero n] {ζ : Kˣ}
    (hζ : IsPrimitiveRoot (ζ : K) n) (N : Module.End ℤ X) (a : Multiplicative X →* Kˣ)
    (h : ∀ x, N x = 0 → a (ofAdd x) ^ n = 1) :
    ∃ d : X →ₗ[ℤ] ℤ, ∀ x, N x = 0 → ζ ^ d x = a (ofAdd x) := by
  let f := LinearMap.toSpanSingleton ℤ (Additive Kˣ) (Additive.ofMul ζ)
  let b := (MonoidHom.toAdditiveRight a).toIntLinearMap
  apply lift_kernel N f b
  intro x hx
  have hr : (a (ofAdd x) : K) ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, h x hx, Units.val_one]
  obtain ⟨j, _, hj⟩ := hζ.eq_pow_of_pow_eq_one hr
  refine ⟨j, ?_⟩
  change ζ ^ (j : ℤ) = a (ofAdd x)
  rw [zpow_natCast]
  exact Units.ext hj

variable [NeZero n] {K : Type v} [Field K] {ζ : Kˣ}

omit [Module.Finite ℤ X] in
theorem cyclicSum_zero_iff (hs : s ^ n = 1) (x : X) :
    cyclicSum s n x = 0 ↔ ∃ m : ℕ, 0 < m ∧ ∃ z, m • x = s z - z := by
  constructor
  · intro hx
    refine ⟨n, NeZero.pos _, -cyclicWeight s n x, ?_⟩
    rw [map_neg, neg_sub_neg, ← neg_sub, act_cyclicWeight_sub hs, hx, zero_sub, neg_neg]
  · rintro ⟨m, hm, z, hz⟩
    apply smul_right_injective X (Int.natCast_ne_zero.mpr hm.ne')
    simp only [Nat.cast_smul_eq_nsmul, smul_zero]
    rw [← map_nsmul, hz, map_sub, cyclicSum_act hs, sub_self]

omit [Module.Free ℤ X] [Module.Finite ℤ X] [NeZero n] in
theorem cyclic_leading_act (hs : s ^ n = 1) (hζ : IsPrimitiveRoot (ζ : K) n)
    (y : X →ₗ[ℤ] ℤ) (x : X) :
    y (cyclicSum s n (s x)) = y (cyclicSum s n x) ∧
      ζ ^ y (cyclicWeight s n (s x)) = ζ ^ y (cyclicSum s n x) * ζ ^ y (cyclicWeight s n x) := by
  refine ⟨by rw [cyclicSum_act hs], ?_⟩
  have h := cyclicWeight_sub hs x
  rw [map_sub] at h
  rw [sub_eq_iff_eq_add.mp h, map_add, map_sub, map_nsmul, nsmul_eq_mul, zpow_add,
    zpow_sub, zpow_mul, (IsPrimitiveRoot.coe_units_iff.mp hζ).zpow_eq_one, one_zpow, inv_one, mul_one]

theorem cyclic_leading_ker (hs : s ^ n = 1) (hζ : IsPrimitiveRoot (ζ : K) n)
    (y : X →ₗ[ℤ] ℤ) : ((∀ x, y (cyclicSum s n x) = 0) ∧
      (∀ x, cyclicSum s n x = 0 → ζ ^ y (cyclicWeight s n x) = 1)) ↔
        ∃ d : X →ₗ[ℤ] ℤ, ∀ x, y x = d (s x) - d x := by
  have hu := IsPrimitiveRoot.coe_units_iff.mp hζ
  constructor
  · rintro ⟨hv, ha⟩
    obtain ⟨d, hd⟩ := lift_integer (n := n) (cyclicSum s n) (y.comp (cyclicWeight s n))
      (fun x hx => (hu.zpow_eq_one_iff_dvd _).mp (ha x hx))
    refine ⟨-d, fun x => ?_⟩
    have he := hd (s x - x) (by rw [map_sub, cyclicSum_act hs, sub_self])
    rw [LinearMap.comp_apply, cyclicWeight_sub hs, map_sub y, hv, map_nsmul, nsmul_eq_mul,
      zero_sub] at he
    rw [← map_sub, LinearMap.neg_apply]
    apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne n))
    rw [mul_neg, he, neg_neg]
  · rintro ⟨d, hd⟩
    refine ⟨fun x => by rw [hd, act_cyclicSum hs, sub_self], fun x hx => ?_⟩
    rw [hd, ← map_sub, act_cyclicWeight_sub hs, hx, zero_sub, map_neg, map_nsmul, nsmul_eq_mul,
      zpow_neg, zpow_mul, hu.zpow_eq_one, one_zpow, inv_one]

omit [Module.Free ℤ X] [Module.Finite ℤ X] [NeZero n] in
private theorem invariant_sum {B : Type*} [AddCommGroup B] (f : X →ₗ[ℤ] B) (n : ℕ)
    (x : X) (hf : ∀ i : ℕ, f ((s ^ i) x) = f x) : f (cyclicSum s n x) = n • f x := by
  simp only [cyclicSum, LinearMap.sum_apply, map_sum, hf, Finset.sum_const, Finset.card_range]

omit [Module.Free ℤ X] [Module.Finite ℤ X] [NeZero n] in
private theorem invariant_pow (v : X →ₗ[ℤ] ℤ) (hv : ∀ x, v (s x) = v x) (x : X) (i : ℕ) :
    v ((s ^ i) x) = v x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', Module.End.mul_apply, hv, ih]

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
private theorem valuation_zero (v : X →ₗ[ℤ] ℤ) (hv : ∀ x, v (s x) = v x) (x : X)
    (hx : cyclicSum s n x = 0) : v x = 0 := by
  have he := invariant_sum v n x (invariant_pow v hv x)
  rw [hx, map_zero, nsmul_eq_mul, eq_comm, mul_eq_zero] at he
  exact he.resolve_left (Int.natCast_ne_zero.mpr (NeZero.ne n))

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
private theorem coefficient_pow (v : X →ₗ[ℤ] ℤ) (a : Multiplicative X →* Kˣ)
    (hv : ∀ x, v (s x) = v x) (ha : ∀ x, a (ofAdd (s x)) = ζ ^ v x * a (ofAdd x))
    (x : X) (hx : cyclicSum s n x = 0) : a (ofAdd x) ^ n = 1 := by
  let b := (MonoidHom.toAdditiveRight a).toIntLinearMap
  have h (i : ℕ) : b ((s ^ i) x) = b x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply, ← ih]
      change a (ofAdd (s ((s ^ i) x))) = a (ofAdd ((s ^ i) x))
      rw [ha, invariant_pow v hv, valuation_zero v hv x hx, zpow_zero, one_mul]
  have he := invariant_sum b n x h
  rw [hx, map_zero] at he
  exact he.symm

theorem cyclic_leading_surjective (hs : s ^ n = 1) (hζ : IsPrimitiveRoot (ζ : K) n)
    (v : X →ₗ[ℤ] ℤ) (a : Multiplicative X →* Kˣ) (hv : ∀ x, v (s x) = v x)
    (ha : ∀ x, a (ofAdd (s x)) = ζ ^ v x * a (ofAdd x)) :
    ∃ y : X →ₗ[ℤ] ℤ, (∀ x, y (cyclicSum s n x) = v x) ∧
      ∀ x, cyclicSum s n x = 0 → ζ ^ y (cyclicWeight s n x) = a (ofAdd x) := by
  obtain ⟨d, hd⟩ := lift_exponent hζ (cyclicSum s n) a (coefficient_pow v a hv ha)
  let b := v - d.comp (s - 1)
  have hb (x : X) : (n : ℤ) ∣ b x := by
    have h := hd (s x - x) (by rw [map_sub, cyclicSum_act hs, sub_self])
    apply ((IsPrimitiveRoot.coe_units_iff.mp hζ).zpow_eq_one_iff_dvd _).mp
    change ζ ^ (v x - d (s x - x)) = 1
    rw [zpow_sub, h, ofAdd_sub, map_div, ha, mul_div_cancel_right, mul_inv_cancel]
  obtain ⟨y, hy⟩ := lift_integer (n := n) 0 b (fun x _ => hb x)
  have he (x : X) : (n : ℤ) * y x = v x - d (s x - x) := hy x rfl
  refine ⟨y, fun x => ?_, fun x hx => ?_⟩
  · apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne n))
    rw [he, invariant_sum v n x (invariant_pow v hv x), act_cyclicSum hs, sub_self, map_zero,
      sub_zero, nsmul_eq_mul]
  · have hw : v (cyclicWeight s n x) = 0 := by
      simp [cyclicWeight, LinearMap.sum_apply, map_sum,
        invariant_pow v hv, valuation_zero v hv x hx]
    rw [← hd x hx]
    apply congrArg (ζ ^ · : ℤ → Kˣ)
    apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne n))
    rw [he, hw, act_cyclicWeight_sub hs, hx, zero_sub, zero_sub, map_neg, neg_neg,
      map_nsmul, nsmul_eq_mul]

theorem cyclicLeadingTerm : CyclicLeadingTermStatement.{u,v} := by
  intro X _ _ _ s n _ hs K _ ζ hζ
  exact ⟨cyclicSum_zero_iff hs, cyclic_leading_act hs hζ, cyclic_leading_ker hs hζ,
    cyclic_leading_surjective hs hζ⟩

end Langlands.Ngo.Local
