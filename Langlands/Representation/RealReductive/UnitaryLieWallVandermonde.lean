import Langlands.Representation.RealReductive.UnitaryExponentialVandermonde
import Langlands.Representation.RealReductive.UnitaryLieSimpleWallCoordinates

/-! # The linear Vandermonde along a simple-wall normal -/

open Function
open scoped Classical ContDiff

namespace Langlands.RealReductive

noncomputable section

set_option autoImplicit false

variable {ι : Type*} {n : ℕ}

local notation "Angles" => TorusAngles ι n

/-- The Weyl permutation interchanging the two angles at a wall. -/
def unitaryLieWallSwap (i : ι) (k l : Fin n) : UnitaryWeylGroup ι n :=
  Function.update 1 i (Equiv.swap k l)

theorem permuteUnitaryAngles_unitaryLieWallSwap (i : ι) {k l : Fin n} (hkl : k < l)
    (x : Angles) :
    permuteUnitaryAngles (unitaryLieWallSwap i k l) x =
      x - (x (i, k) - x (i, l)) • unitaryLieWallNormal i k l := by
  ext ⟨j, a⟩
  change x (j, unitaryLieWallSwap i k l j a) =
    x (j, a) - (x (i, k) - x (i, l)) * unitaryLieWallNormal i k l (j, a)
  by_cases hj : j = i
  · subst j
    rw [unitaryLieWallSwap, Function.update_self]
    by_cases ha : a = k
    · subst a
      simp [unitaryLieWallNormal_left hkl]
    by_cases hb : a = l
    · subst a
      simp [unitaryLieWallNormal_right hkl]
    rw [Equiv.swap_apply_of_ne_of_ne ha hb,
      unitaryLieWallNormal_other (i, a) (by simpa using ha) (by simpa using hb)]
    ring
  · rw [unitaryLieWallSwap, Function.update_of_ne hj,
      unitaryLieWallNormal_other (j, a) (by simp [hj]) (by simp [hj])]
    simp

theorem permuteUnitaryAngles_unitaryLieWallSwap_normalLine
    {i : ι} {k l : Fin n} (hkl : k < l) {x : Angles} (hx : x (i, k) = x (i, l)) (t : ℝ) :
    permuteUnitaryAngles (unitaryLieWallSwap i k l) (x + t • unitaryLieWallNormal i k l) =
      x + (-t) • unitaryLieWallNormal i k l := by
  rw [permuteUnitaryAngles_unitaryLieWallSwap i hkl]
  have hg : (x + t • unitaryLieWallNormal i k l) (i, k) -
      (x + t • unitaryLieWallNormal i k l) (i, l) = 2 * t := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitaryLieWallNormal_left hkl,
      unitaryLieWallNormal_right hkl, hx]
    ring
  rw [hg]
  module

variable [Fintype ι]

@[simp]
theorem unitaryWeylSign_unitaryLieWallSwap (i : ι) {k l : Fin n} (hkl : k < l) :
    unitaryWeylSign (unitaryLieWallSwap i k l) = -1 := by
  unfold unitaryWeylSign
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _) ?_]
  · simp [unitaryLieWallSwap, Equiv.Perm.sign_swap hkl.ne]
  · intro j _ hj
    simp [unitaryLieWallSwap, Function.update_of_ne hj]

/-- The linear Vandermonde with the factor for the specified pair omitted. -/
def unitaryLieWallVandermonde (i : ι) (k l : Fin n) (x : Angles) : ℂ :=
  ∏ j : ι, ∏ a : Fin n, ∏ b : Fin n,
    if a < b ∧ ¬(j = i ∧ a = k ∧ b = l) then
      ((x (j, a) - x (j, b) : ℝ) : ℂ) * Complex.I else 1

theorem contDiff_unitaryLieWallVandermonde (i : ι) (k l : Fin n) :
    ContDiff ℝ ∞ (unitaryLieWallVandermonde i k l) := by
  unfold unitaryLieWallVandermonde
  refine contDiff_prod fun j _ => contDiff_prod fun a _ => contDiff_prod fun b _ => ?_
  split_ifs
  · exact (Complex.ofRealCLM.contDiff.comp
      ((contDiff_apply ℝ _ (j, a)).sub (contDiff_apply ℝ _ (j, b)))).mul contDiff_const
  · exact contDiff_const

theorem unitaryLieVandermonde_eq_mul_wallVandermonde
    (i : ι) {k l : Fin n} (hkl : k < l) (x : Angles) :
    unitaryLieVandermonde x = (((x (i, k) - x (i, l) : ℝ) : ℂ) * Complex.I) *
      unitaryLieWallVandermonde i k l x := by
  let r (j : ι) (a b : Fin n) : ℂ := ((x (j, a) - x (j, b) : ℝ) : ℂ) * Complex.I
  let s (j : ι) (a b : Fin n) : ℂ := if j = i ∧ a = k ∧ b = l then r j a b else 1
  have hs : (∏ j, ∏ a, ∏ b, s j a b) = r i k l := by
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _) ?_]
    · rw [Finset.prod_eq_single_of_mem k (Finset.mem_univ _) ?_]
      · rw [Finset.prod_eq_single_of_mem l (Finset.mem_univ _) ?_]
        · simp [s]
        · intro b _ hb
          simp [s, hb]
      · intro a _ ha
        simp [s, ha]
    · intro j _ hj
      simp [s, hj]
  change _ = r i k l * _
  rw [← hs]
  unfold unitaryLieVandermonde unitaryLieWallVandermonde
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun a _ =>
    Finset.prod_congr rfl fun b _ => ?_
  by_cases h : j = i ∧ a = k ∧ b = l
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simp [s, r, hkl]
  · by_cases hab : a < b <;> simp [s, r, h, hab]

theorem unitaryLieVandermonde_wallNormal
    {i : ι} {k l : Fin n} (hkl : k < l) {x : Angles} (hx : x (i, k) = x (i, l)) (t : ℝ) :
    unitaryLieVandermonde (x + t • unitaryLieWallNormal i k l) =
      (2 * (t : ℂ) * Complex.I) *
        unitaryLieWallVandermonde i k l (x + t • unitaryLieWallNormal i k l) := by
  rw [unitaryLieVandermonde_eq_mul_wallVandermonde i hkl]
  congr 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitaryLieWallNormal_left hkl,
    unitaryLieWallNormal_right hkl, hx, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_neg]
  ring

theorem unitaryLieWallVandermonde_wallNormal_even
    {i : ι} {k l : Fin n} (hkl : k < l) {x : Angles} (hx : x (i, k) = x (i, l)) :
    Function.Even (fun t : ℝ => unitaryLieWallVandermonde i k l
      (x + t • unitaryLieWallNormal i k l)) := by
  intro t
  by_cases ht : t = 0
  · simp [ht]
  have h := unitaryLieVandermonde_permuteUnitaryAngles (unitaryLieWallSwap i k l)
    (x + t • unitaryLieWallNormal i k l)
  rw [permuteUnitaryAngles_unitaryLieWallSwap_normalLine hkl hx,
    unitaryWeylSign_unitaryLieWallSwap i hkl, unitaryLieVandermonde_wallNormal hkl hx,
    unitaryLieVandermonde_wallNormal hkl hx, Complex.ofReal_neg] at h
  refine mul_left_cancel₀ (a := 2 * (t : ℂ) * Complex.I) ?_ ?_
  · exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr ht)) Complex.I_ne_zero
  · linear_combination -h

end

end Langlands.RealReductive
