import Langlands.Representation.Hecke.SphericalRootGrid

/-! # Translations and simple reflections at the special point -/

noncomputable section

namespace Langlands.Hecke.SphericalTranslation

open Geometry.Building Geometry.Building.AffineRootSystem

variable {V A : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
  {Ψ : Set (A →ᵃ[ℝ] ℝ)} {x : A}

def IsShift (g : affineWeylGroup Ψ) (v : V) : Prop := ∀ y : A, g.val y = v +ᵥ y

namespace IsShift

variable {v u : V} {g h : affineWeylGroup Ψ}

theorem one : IsShift (1 : affineWeylGroup Ψ) (0 : V) := fun y => (zero_vadd V y).symm

theorem mul (hg : IsShift g v) (hh : IsShift h u) : IsShift (g * h) (v + u) := by
  intro y
  change g.val (h.val y) = _
  rw [hg, hh, vadd_vadd]

theorem inv (hg : IsShift g v) : IsShift g⁻¹ (-v) := by
  intro y
  apply g.val.injective
  change (g.val * g.val⁻¹) y = _
  rw [mul_inv_cancel, hg, vadd_vadd, add_neg_cancel, zero_vadd]
  rfl

theorem pow (hg : IsShift g v) (n : ℕ) : IsShift (g ^ n) (n • v) := by
  induction n with
  | zero => rw [pow_zero, zero_smul]; exact one
  | succ n ih => rw [pow_succ, succ_nsmul]; exact ih.mul hg

theorem prod {ι : Type*} {f : ι → affineWeylGroup Ψ} {d : ι → V}
    (hf : ∀ i, IsShift (f i) (d i)) (L : List ι) : IsShift (L.map f).prod (L.map d).sum := by
  induction L with
  | nil => exact one
  | cons i L ih => simpa only [List.map_cons, List.prod_cons, List.sum_cons] using (hf i).mul ih

theorem eq (hg : IsShift g v) (hh : IsShift h u) (he : v = u) : g = h := by
  apply Subtype.ext
  ext y
  rw [hg, hh, he]

theorem commute (hg : IsShift g v) (hh : IsShift h u) : Commute g h :=
  (hg.mul hh).eq (hh.mul hg) (add_comm _ _)

theorem coord (hg : IsShift g v) (C : Sector Ψ x) (a : derivativeRoots Ψ)
    (h : affineWeylGroup Ψ) : C.coord a (g * h) = a.val v + C.coord a h := by
  change a.val (g.val (h.val C.point) -ᵥ x) = _
  rw [hg, vadd_vsub_assoc, map_add]; rfl

theorem coord_self (hg : IsShift g v) (C : Sector Ψ x) (a : derivativeRoots Ψ) :
    C.coord a g = a.val v + a.val C.d := by
  simpa using hg.coord C a 1

end IsShift

namespace Sector

variable (C : Sector Ψ x) (i : C.base.support)

def s := C.refl i.val 0

def r := C.refl i.val 1

def step := C.r i * C.s i

def t := (C.list.map C.step).prod

def b := C.t * (C.step i)⁻¹

def w := C.t * C.s i

def delta := C.ray - C.cor i.val

theorem s_sq : C.s i * C.s i = 1 := C.refl_sq _ _

theorem s_apply (v : V) : (C.s i).val (v +ᵥ x) = (v - i.val.val v • C.cor i.val) +ᵥ x := by
  rw [s, refl_apply, form_apply, Int.cast_zero, sub_zero, vadd_vadd, neg_smul, add_comm,
    sub_eq_add_neg]

theorem s_fix : (C.s i).val x = x := by simpa using C.s_apply i 0

theorem two_cor : i.val.val (C.cor i.val) = 2 := C.grid.sys.derivative_apply_coroot _

theorem two_ray : i.val.val C.ray = 2 := C.two i

theorem zero_delta : i.val.val (C.delta i) = 0 := by
  rw [delta, map_sub, C.two_ray i, C.two_cor, sub_self]

theorem step_shift : IsShift (C.step i) (C.cor i.val) := by
  intro y
  let z := (C.s i).val y
  have hy : (C.s i).val z = y := by
    change (C.s i * C.s i).val y = y
    rw [s_sq]; rfl
  change (C.refl i.val 1).val z = _
  rw [refl_apply]
  conv => rhs; arg 2; rw [← hy, s, refl_apply]
  rw [vadd_vadd]
  congr 1
  change (-(i.val.val (z -ᵥ x) - (↑(1 : ℤ) : ℝ))) • _ =
    _ + (-(i.val.val (z -ᵥ x) - (↑(0 : ℤ) : ℝ))) • _
  push_cast
  module

theorem t_shift : IsShift C.t C.ray :=
  IsShift.prod (f := C.step) (d := fun j => C.cor j.val) C.step_shift C.list

theorem b_shift : IsShift (C.b i) (C.delta i) := by
  rw [delta, sub_eq_add_neg]; exact C.t_shift.mul (C.step_shift i).inv

theorem t_pow_injective : Function.Injective fun n : ℕ => C.t ^ n := by
  intro m n h
  have he := (C.t_shift.pow m) x
  change C.t ^ m = C.t ^ n at h
  rw [h, C.t_shift.pow n, vadd_right_cancel_iff] at he
  obtain ⟨i⟩ := C.simple_ne
  have h' := congrArg i.val.val he
  rw [map_nsmul, map_nsmul, C.two_ray i, nsmul_eq_mul, nsmul_eq_mul] at h'
  exact_mod_cast (mul_right_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) h').symm

theorem s_b : C.s i * C.b i = C.b i * C.s i := by
  apply Subtype.ext
  ext y
  change (C.s i).val ((C.b i).val y) = (C.b i).val ((C.s i).val y)
  rw [C.b_shift i, C.b_shift i]
  obtain ⟨v, rfl⟩ : ∃ v : V, y = v +ᵥ x := ⟨y -ᵥ x, (vsub_vadd _ _).symm⟩
  rw [vadd_vadd, C.s_apply, C.s_apply, map_add, C.zero_delta, zero_add, vadd_vadd, add_sub_assoc]

theorem w_s : C.w i * C.s i = C.t := by rw [w, mul_assoc, s_sq, mul_one]

theorem r_b : C.r i * C.b i = C.w i := by
  have hr : C.r i = C.step i * C.s i := by rw [step, mul_assoc, s_sq, mul_one]
  rw [hr, mul_assoc, C.s_b, ← mul_assoc, ((C.step_shift i).commute (C.b_shift i)).eq]
  simp [w, b, mul_assoc]

theorem w_sq : C.w i * C.w i = C.b i * C.b i := by
  have hr : C.r i * C.r i = 1 := C.refl_sq _ _
  have h : C.b i * C.r i = C.w i := by
    rw [b, step, mul_inv_rev, mul_assoc, mul_assoc, inv_mul_cancel, mul_one,
      show (C.s i)⁻¹ = C.s i from inv_eq_of_mul_eq_one_right (C.s_sq i), w]
  conv => lhs; lhs; rw [← h]
  conv => lhs; rhs; rw [← C.r_b i]
  rw [mul_assoc, ← mul_assoc (C.r i), hr, one_mul]

theorem r_w_sq : C.r i * (C.w i * C.w i) = C.b i * C.w i := by
  rw [C.w_sq, ← mul_assoc, C.r_b, w, mul_assoc, C.s_b, ← mul_assoc,
    (C.t_shift.commute (C.b_shift i)).eq, mul_assoc]

end Sector

end Langlands.Hecke.SphericalTranslation
