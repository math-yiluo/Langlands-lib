import Langlands.LinearAlgebra.NilpotentCommutatorProduct
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Tactic.Module

/-! # The Jacobson–Morozov theorem in characteristic zero -/

open Langlands.LinearAlgebra LieAlgebra Module

set_option autoImplicit false

namespace Langlands.Algebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k L : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
  [FiniteDimensional k L]

private theorem mem_range_ad_sq_of_isNilpotent_ad [IsKilling k L] (e : L)
    (he : IsNilpotent (LieAlgebra.ad k L e)) : e ∈ (LieAlgebra.ad k L e ^ 2).range := by
  let A := LieAlgebra.ad k L e
  let B := killingForm k L
  have hB : B.Nondegenerate := IsKilling.killingForm_nondegenerate k L
  have hskew (x y : L) : B (A x) y = -B x (A y) := LieModule.traceForm_apply_lie_apply' k L L e x y
  have hsq (x y : L) : B ((A ^ 2) x) y = B x ((A ^ 2) y) := by
    rw [pow_two, Module.End.mul_apply, Module.End.mul_apply, hskew, hskew, neg_neg]
  have hle : (A ^ 2).range ≤ B.orthogonal (A ^ 2).ker := by
    rintro _ ⟨x, rfl⟩ y hy
    change B y ((A ^ 2) x) = 0
    rw [← hsq, LinearMap.mem_ker.mp hy, map_zero]
    rfl
  have heq : (A ^ 2).range = B.orthogonal (A ^ 2).ker := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [LinearMap.BilinForm.finrank_orthogonal hB]
    exact Nat.sub_le_of_le_add (A ^ 2).finrank_range_add_finrank_ker.ge
  change e ∈ (A ^ 2).range
  rw [heq]
  intro y hy
  have hy' : ⁅e, ⁅e, y⁆⁆ = 0 := by
    have h := LinearMap.mem_ker.mp hy
    rw [pow_two, Module.End.mul_apply] at h
    exact h
  let D := LieAlgebra.ad k L y
  have hc : Commute A (A * D - D * A) := by
    apply sub_eq_zero.mp
    change ⁅LieAlgebra.ad k L e, ⁅LieAlgebra.ad k L e, LieAlgebra.ad k L y⁆⁆ = 0
    rw [← LieHom.map_lie, ← LieHom.map_lie, hy', map_zero]
  have hnil := nilpotentCommutatorProduct A D he hc
  change killingForm k L y e = 0
  rw [LieModule.traceForm_comm, killingForm_apply_apply, ← Module.End.mul_eq_comp]
  exact isNilpotent_iff_eq_zero.mp (LinearMap.isNilpotent_trace_of_isNilpotent hnil)

omit [CharZero k] in
/-- Commuting a lowering operator past a power of its raising operator
expresses the error using the Cartan operator. -/
theorem pow_succ_mul_eq_of_sl2_pair {V : Type*} [AddCommGroup V] [Module k V]
    {A B H : End k V}
    (hAB : A * B = B * A + H) (hHA : H * A = A * H + (2 : k) • A) (n : ℕ) :
    A ^ (n + 1) * B = B * A ^ (n + 1) + ((n : k) + 1) • ((H - (n : k) • 1) * A ^ n) := by
  have hshift (c : k) : A * (H - c • 1) = (H - (c + 2) • 1) * A := by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hHA, add_smul]
    abel
  induction n with
  | zero => simpa only [Nat.cast_zero, zero_add, zero_smul, sub_zero, pow_zero, pow_one,
      mul_one, one_smul] using hAB
  | succ n ih =>
    push_cast
    calc
      A ^ (n + 1 + 1) * B = A * (A ^ (n + 1) * B) := by rw [pow_succ', mul_assoc]
      _ = A * (B * A ^ (n + 1) + ((n : k) + 1) • ((H - (n : k) • 1) * A ^ n)) :=
        congrArg (A * ·) ih
      _ = (B * A + H) * A ^ (n + 1) +
          ((n : k) + 1) • ((H - ((n : k) + 2) • 1) * A ^ (n + 1)) := by
        rw [mul_add, ← mul_assoc A B, hAB, mul_smul_comm, ← mul_assoc A (H - _),
          hshift, mul_assoc (H - _), ← pow_succ']
      _ = _ := by
        simp only [add_mul, mul_assoc B A, ← pow_succ', sub_mul, smul_mul_assoc, one_mul,
          smul_sub, smul_smul]
        module

/-- An Euler element in the image of the nilpotent adjoint action can be
completed to an `sl₂` triple. -/
theorem exists_isSl2Triple_of_euler_mem_ad_range {e h : L} (he : e ≠ 0)
    (hA : IsNilpotent (LieAlgebra.ad k L e)) (hhe : ⁅h, e⁆ = (2 : k) • e)
    (hr : h ∈ (LieAlgebra.ad k L e).range) : ∃ f : L, IsSl2Triple h e f := by
  let A := LieAlgebra.ad k L e
  let H := LieAlgebra.ad k L h
  obtain ⟨f₀, hf₀⟩ := hr
  let B := LieAlgebra.ad k L f₀
  have hAB₀ : A * B - B * A = H := by
    change ⁅LieAlgebra.ad k L e, LieAlgebra.ad k L f₀⁆ = _
    rw [← LieHom.map_lie, show ⁅e, f₀⁆ = h from hf₀]
  have hHA₀ : H * A - A * H = (2 : k) • A := by
    change ⁅LieAlgebra.ad k L h, LieAlgebra.ad k L e⁆ = _
    rw [← LieHom.map_lie, hhe, map_smul]
  have hAB : A * B = B * A + H := (sub_eq_iff_eq_add.mp hAB₀).trans (add_comm _ _)
  have hHA : H * A = A * H + (2 : k) • A := (sub_eq_iff_eq_add.mp hHA₀).trans (add_comm _ _)
  let T := H + (2 : k) • (1 : End k L)
  let K := A.ker
  have hTA : A * T = H * A := by
    change A * (H + (2 : k) • 1) = H * A
    rw [mul_add, mul_smul_comm, mul_one, hHA]
  have hK (v : L) (hv : v ∈ K) : T v ∈ K := by
    change A (T v) = 0
    rw [← Module.End.mul_apply, hTA, Module.End.mul_apply, LinearMap.mem_ker.mp hv, map_zero]
  let Q := T.restrict hK
  have hQ : Function.Injective Q := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    apply Subtype.ext
    have hTx : T (x : L) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    have hAx : A (x : L) = 0 := LinearMap.mem_ker.mp x.property
    have hHx : H (x : L) = -((2 : k) • (x : L)) := by
      calc
        H (x : L) = T (x : L) - (2 : k) • (x : L) := (add_sub_cancel_right _ _).symm
        _ = _ := by rw [hTx, zero_sub]
    have hdeep (m : ℕ) : (x : L) ∈ (A ^ m).range := by
      induction m with
      | zero => exact ⟨x, by rw [pow_zero, Module.End.one_apply]⟩
      | succ m ih =>
        obtain ⟨y, hy⟩ := ih
        have hAy : (A ^ (m + 1)) y = 0 := by rw [pow_succ', Module.End.mul_apply, hy, hAx]
        have hh := LinearMap.congr_fun (pow_succ_mul_eq_of_sl2_pair hAB hHA m) y
        change (A ^ (m + 1)) (B y) =
          B ((A ^ (m + 1)) y) + ((m : k) + 1) • (H ((A ^ m) y) - (m : k) • (A ^ m) y) at hh
        rw [hAy, map_zero, zero_add, hy, hHx, ← neg_smul, ← sub_smul, smul_smul] at hh
        let c : k := ((m : k) + 1) * (-2 - (m : k))
        have hcast : -2 - (m : k) = -((m + 2 : ℕ) : k) := by push_cast; ring
        have hc : c ≠ 0 := mul_ne_zero (Nat.cast_add_one_ne_zero m)
          (hcast.symm ▸ neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega : m + 2 ≠ 0)))
        refine ⟨c⁻¹ • B y, ?_⟩
        rw [map_smul, hh, ← show c = ((m : k) + 1) * (-2 - (m : k)) from rfl,
          smul_smul, inv_mul_cancel₀ hc, one_smul]
    obtain ⟨n, hn⟩ := hA
    obtain ⟨y, hy⟩ := hdeep n
    change A ^ n = 0 at hn
    rw [hn] at hy
    exact hy.symm
  have hfK : T f₀ ∈ K := by
    change A (T f₀) = 0
    rw [← Module.End.mul_apply, hTA, Module.End.mul_apply, show A f₀ = h from hf₀]
    exact lie_self h
  obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.mp hQ ⟨T f₀, hfK⟩
  have hyT : T (y : L) = T f₀ := congrArg Subtype.val hy
  have hTf : T (f₀ - (y : L)) = 0 := by rw [map_sub, hyT, sub_self]
  have hAs : A (y : L) = 0 := LinearMap.mem_ker.mp y.property
  refine ⟨f₀ - (y : L), ⟨?_, ?_, ?_, ?_⟩⟩
  · intro h0
    exact (smul_ne_zero (two_ne_zero : (2 : k) ≠ 0) he) (by simpa [h0] using hhe.symm)
  · change A (f₀ - (y : L)) = h
    rw [map_sub, hAs, sub_zero]
    exact hf₀
  · simpa only [← Nat.cast_smul_eq_nsmul k, Nat.cast_ofNat] using hhe
  · change H (f₀ - (y : L)) = -(2 • (f₀ - (y : L)))
    have hh : H (f₀ - (y : L)) = -((2 : k) • (f₀ - (y : L))) := by
      calc
        _ = T (f₀ - (y : L)) - (2 : k) • (f₀ - (y : L)) := (add_sub_cancel_right _ _).symm
        _ = _ := by rw [hTf, zero_sub]
    simpa only [← Nat.cast_smul_eq_nsmul k, Nat.cast_ofNat] using hh

/-- The Jacobson–Morozov assertion for Lie algebras with nondegenerate
Killing form over a field of characteristic zero. -/
def JacobsonMorozovStatement (k L : Type*) [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] [IsKilling k L] : Prop :=
  ∀ e : L, e ≠ 0 → IsNilpotent (LieAlgebra.ad k L e) → ∃ h f : L, IsSl2Triple h e f

theorem jacobsonMorozov [IsKilling k L] : JacobsonMorozovStatement k L := by
  intro e he hnil
  let A := LieAlgebra.ad k L e
  obtain ⟨x, hx⟩ := mem_range_ad_sq_of_isNilpotent_ad e hnil
  let z := (-2 : k) • x
  let h := A z
  have hA : ⁅e, h⁆ = (-2 : k) • e := by
    change A (A ((-2 : k) • x)) = _
    rw [map_smul, map_smul, ← Module.End.mul_apply, ← pow_two]
    exact congrArg ((-2 : k) • ·) hx
  have hhe : ⁅h, e⁆ = (2 : k) • e := by rw [← lie_skew h e, hA, neg_smul, neg_neg]
  obtain ⟨f, hf⟩ := exists_isSl2Triple_of_euler_mem_ad_range he hnil hhe ⟨z, rfl⟩
  exact ⟨h, f, hf⟩

end Langlands.Algebra
