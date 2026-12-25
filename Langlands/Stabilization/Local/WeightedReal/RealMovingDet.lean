import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower
import Langlands.LinearAlgebra.JordanChevalleyFunctoriality
import Langlands.Endoscopy.Weighted.RadicalNormalizationReduction

/-! # Moving determinants and the additive Jordan decomposition -/

noncomputable section

open Langlands.LinearAlgebra Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.Unramified.RadicalNormalization

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

private theorem det_sub_nilpotent (b n : Module.End ℝ V) (hb : b.det ≠ 0)
    (hn : IsNilpotent n) (hc : Commute b n) : LinearMap.det (b - n) = b.det := by
  have hu : IsUnit b := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hb)
  have hi : Commute (↑hu.unit⁻¹ : Module.End ℝ V) n := by
    apply Commute.units_inv_left
    rw [hu.unit_spec]
    exact hc
  have he : b - n = b * (1 - (↑hu.unit⁻¹ : Module.End ℝ V) * n) := by
    rw [mul_sub, mul_one, ← mul_assoc, hu.mul_val_inv, one_mul]
  rw [he, map_mul, det_one_sub_of_isNilpotent (hi.isNilpotent_mul_left hn), mul_one]

omit [FiniteDimensional ℝ V] in
private theorem ker_of_power (b n : Module.End ℝ V)
    (h : ∀ x, b (b x) = 0 → b x = 0) (hn : IsNilpotent n) (hc : Commute b n)
    (x : V) (hx : b x = n x) : b x = 0 := by
  have he (k : ℕ) : (b ^ k) x = (n ^ k) x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, Module.End.mul_apply, hx, ← Module.End.mul_apply,
        (hc.pow_left k).eq, Module.End.mul_apply, ih, ← Module.End.mul_apply, pow_succ']
  obtain ⟨k, hk⟩ := hn
  have hv : (b ^ k) x = 0 := by rw [he, hk]; rfl
  clear he hk
  induction k with
  | zero =>
    change x = 0 at hv
    rw [hv, map_zero]
  | succ k ih =>
    cases k with
    | zero => simpa using hv
    | succ k =>
      rw [pow_succ' b, Module.End.mul_apply, pow_succ' b, Module.End.mul_apply] at hv
      exact ih (by rw [pow_succ', Module.End.mul_apply]; exact h _ hv)

private theorem fixed_semisimple (a : Module.End ℝ V) (x : V) (hx : a x = x) :
    jordanSemisimplePart a x = x := by
  let i : ℝ →ₗ[ℝ] V := LinearMap.toSpanSingleton ℝ V x
  have hi : a.comp i = i.comp (1 : Module.End ℝ ℝ) := by
    apply LinearMap.ext
    intro r
    change a (r • x) = r • x
    rw [map_smul, hx]
  have h := jordanSemisimplePart_intertwines i hi
  rw [jordanSemisimplePart_eq_of_decomposition (1 : Module.End ℝ ℝ) 0 1
    (by simp) Module.End.isSemisimple_id (Commute.zero_left _) (zero_add _).symm] at h
  have he := LinearMap.congr_fun h 1
  change jordanSemisimplePart a ((1 : ℝ) • x) = (1 : ℝ) • x at he
  simpa using he

private theorem det_on_quotient (b c : Module.End ℝ V) (K : Submodule ℝ V)
    (hb : K ≤ K.comap b) (hc : K ≤ K.comap c)
    (hd : (K.mapQ K b hb).det ≠ 0) (hn : IsNilpotent (b - c)) (hbc : Commute b c) :
    (K.mapQ K c hc).det = (K.mapQ K b hb).det := by
  let B := K.mapQ K b hb
  let C := K.mapQ K c hc
  have hq : IsNilpotent (B - C : Module.End ℝ (V ⧸ K)) := by
    apply isNilpotent_of_surjective_intertwiner K.mkQ K.mkQ_surjective _ hn
    ext x
    change K.mkQ (b x) - K.mkQ (c x) = K.mkQ (b x - c x)
    exact (map_sub _ _ _).symm
  have he : Commute B C := by
    change B * C = C * B
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := K.mkQ_surjective y
    exact congrArg K.mkQ (LinearMap.congr_fun hbc.eq x)
  have ht := det_sub_nilpotent B (B - C) hd hq ((Commute.refl B).sub_right he)
  rwa [sub_sub_cancel] at ht

private theorem moving_eq_quot (a : Module.End ℝ V) (K : Submodule ℝ V)
    (hk : K = LinearMap.ker (1 - a : Module.End ℝ V))
    (h : K ≤ K.comap (1 - a : Module.End ℝ V)) :
    movingDet a = (K.mapQ K (1 - a : Module.End ℝ V) h).det := by
  subst K
  rfl

/-- If the displacement has no Jordan block of length two or more at zero,
passing to the semisimple part preserves its moving determinant. -/
theorem movingDet_jordan (a : Module.End ℝ V)
    (h : ∀ x, (1 - a : Module.End ℝ V) ((1 - a : Module.End ℝ V) x) = 0 →
      (1 - a : Module.End ℝ V) x = 0)
    (hd : movingDet a ≠ 0) : movingDet (jordanSemisimplePart a) = movingDet a := by
  obtain ⟨_, hn, _, hc⟩ := jordanSemisimplePart_properties a
  let b : Module.End ℝ V := 1 - a
  let c : Module.End ℝ V := 1 - jordanSemisimplePart a
  have hn' : IsNilpotent (b - c) := by
    rw [show b - c = -jordanNilpotentPart a by unfold b c jordanNilpotentPart; abel]
    exact hn.neg
  have ha : Commute a (jordanSemisimplePart a) := by
    have ht := hc.add_left (Commute.refl (jordanSemisimplePart a))
    rwa [jordanNilpotentPart, sub_add_cancel] at ht
  have hbc : Commute b c :=
    (Commute.one_left _).sub_left ((Commute.one_right a).sub_right ha)
  let K := LinearMap.ker b
  have hk : K = LinearMap.ker c := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro hx
      change x - a x = 0 at hx
      change x - jordanSemisimplePart a x = 0
      exact sub_eq_zero.mpr (fixed_semisimple a x (sub_eq_zero.mp hx).symm).symm
    · intro hx
      apply ker_of_power b (b - c) h hn' ((Commute.refl b).sub_right hbc) x
      change b x = b x - c x
      rw [hx, sub_zero]
  have hb : K ≤ K.comap b := fun x hx => (show b x ∈ K by
    rw [LinearMap.mem_ker.mp hx]; exact K.zero_mem)
  have hs : K ≤ K.comap c := fun x hx => (show c x ∈ K by
    rw [LinearMap.mem_ker.mp (show x ∈ LinearMap.ker c from hk ▸ hx)]; exact K.zero_mem)
  rw [moving_eq_quot a K rfl hb] at hd ⊢
  rw [moving_eq_quot _ K hk hs]
  exact det_on_quotient b c K hb hs hd hn' hbc

end Langlands.Stabilization.Local.WeightedReal
