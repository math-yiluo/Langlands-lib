import Langlands.BaseChange.Unitary.LangProduct
import Mathlib.Topology.Constructions

/-! # Lang maps for cyclic products -/

set_option autoImplicit false

open Langlands.GroupTheory (LangSurjective)

namespace Langlands.BaseChange.Unitary

variable {G : Type*} [Group G] {m : ℕ}

/-- Shift the factors toward zero, applying `φ` at the last factor. -/
def cyclicLangShift (φ : MulAut G) : MulAut (Fin (m + 1) → G) where
  toFun x := Fin.lastCases (φ (x 0)) fun i => x i.succ
  invFun x := Fin.cases (φ.symm (x (Fin.last m))) fun i => x i.castSucc
  left_inv x := funext fun j => by
    induction j using Fin.cases with
    | zero => simp
    | succ i => simp
  right_inv x := funext fun j => by
    induction j using Fin.lastCases with
    | last => simp
    | cast i => simp
  map_mul' x y := funext fun j => by
    induction j using Fin.lastCases with
    | last => simp
    | cast i => simp

@[simp] theorem cyclicLangShift_castSucc (φ : MulAut G) (x : Fin (m + 1) → G) (i : Fin m) :
    cyclicLangShift φ x i.castSucc = x i.succ := by
  change Fin.lastCases (φ (x 0)) (fun j => x j.succ) i.castSucc = x i.succ
  simp

@[simp] theorem cyclicLangShift_last (φ : MulAut G) (x : Fin (m + 1) → G) :
    cyclicLangShift φ x (Fin.last m) = φ (x 0) := by
  change Fin.lastCases (φ (x 0)) (fun j => x j.succ) (Fin.last m) = φ (x 0)
  simp

theorem continuous_cyclicLangShift [TopologicalSpace G] (φ : MulAut G) (hφ : Continuous φ) :
    Continuous (cyclicLangShift (m := m) φ) := by
  apply continuous_pi
  intro i
  induction i using Fin.lastCases with
  | last => simpa only [cyclicLangShift_last, Function.comp_def] using
      hφ.comp (continuous_apply (0 : Fin (m + 1)))
  | cast j => simpa only [cyclicLangShift_castSucc] using (continuous_apply j.succ :
      Continuous (fun x : Fin (m + 1) → G => x j.succ))

/-- The first coordinate reads the next input coordinate until the wrap. -/
theorem cyclicLangShift_pow_zero (φ : MulAut G) (i : Fin (m + 1)) (x : Fin (m + 1) → G) :
    ((cyclicLangShift φ ^ i.val) x) 0 = x i := by
  induction i using Fin.induction generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [Fin.val_succ, pow_succ, MulAut.mul_apply, ← Fin.val_castSucc i, ih,
      cyclicLangShift_castSucc]

/-- One complete circuit applies the wrap automorphism to each coordinate. -/
theorem cyclicLangShift_full_turn (φ : MulAut G) :
    cyclicLangShift (m := m) φ ^ (m + 1) = MulEquiv.piCongrRight (fun _ => φ) := by
  let S := cyclicLangShift (m := m) φ
  have hzero (x : Fin (m + 1) → G) : (S ^ (m + 1)) x 0 = φ (x 0) := by
    rw [pow_succ, MulAut.mul_apply]
    exact (cyclicLangShift_pow_zero φ (Fin.last m) (S x)).trans (cyclicLangShift_last φ x)
  apply MulEquiv.ext
  intro x
  funext i
  change (S ^ (m + 1)) x i = φ (x i)
  calc
    (S ^ (m + 1)) x i = (S ^ i.val) ((S ^ (m + 1)) x) 0 :=
      (cyclicLangShift_pow_zero φ i ((S ^ (m + 1)) x)).symm
    _ = (S ^ (m + 1)) ((S ^ i.val) x) 0 := by
      rw [← MulAut.mul_apply, ← MulAut.mul_apply]
      exact congrArg (fun T : MulAut (Fin (m + 1) → G) => T x 0)
        ((Commute.refl S).pow_pow i.val (m + 1)).eq
    _ = φ (x i) := by rw [hzero, cyclicLangShift_pow_zero]

theorem cyclicLangShift_pow_full_turn (φ : MulAut G) (d : ℕ)
    (x : Fin (m + 1) → G) (i : Fin (m + 1)) :
    (cyclicLangShift φ ^ ((m + 1) * d)) x i = (φ ^ d) (x i) := by
  rw [pow_mul, cyclicLangShift_full_turn]
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply]
    change φ (((MulEquiv.piCongrRight (fun _ : Fin (m + 1) => φ)) ^ d) x i) = _
    rw [ih]

/-- Solving the Lang equation at the wrap determines the other coordinates. -/
theorem langSurjective_cyclicLangShift (φ : MulAut G) (hφ : LangSurjective φ) :
    LangSurjective (cyclicLangShift (m := m) φ) := by
  intro a
  let p : Fin (m + 1) → G := Fin.induction 1 fun i p => p * a i.castSucc
  have hp0 : p 0 = 1 := rfl
  have hp (i : Fin m) : p i.succ = p i.castSucc * a i.castSucc := by
    simp [p]
  obtain ⟨b, hb⟩ := hφ (p (Fin.last m) * a (Fin.last m))
  refine ⟨fun i => b * p i, funext fun i => ?_⟩
  induction i using Fin.lastCases with
  | last =>
    change (b * p (Fin.last m))⁻¹ * cyclicLangShift φ (fun i => b * p i) (Fin.last m) = _
    rw [cyclicLangShift_last, hp0, mul_one, mul_inv_rev, mul_assoc, hb, inv_mul_cancel_left]
  | cast i =>
    change (b * p i.castSucc)⁻¹ * cyclicLangShift φ (fun i => b * p i) i.castSucc = _
    rw [cyclicLangShift_castSucc, hp, ← mul_assoc b, inv_mul_cancel_left]

/-- Full turns reduce the Lang equation to one equation on each factor. -/
theorem langSurjective_cyclicLangShift_pow_full_turn (φ : MulAut G) (d : ℕ)
    (hφ : LangSurjective (φ ^ d : MulAut G)) :
    LangSurjective (cyclicLangShift (m := m) φ ^ ((m + 1) * d) : MulAut _) := by
  intro a
  choose b hb using fun i => hφ (a i)
  refine ⟨b, funext fun i => ?_⟩
  change (b i)⁻¹ * (cyclicLangShift φ ^ ((m + 1) * d)) b i = a i
  rw [cyclicLangShift_pow_full_turn]
  exact hb i

end Langlands.BaseChange.Unitary
