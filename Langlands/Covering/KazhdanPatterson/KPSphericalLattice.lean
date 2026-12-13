import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! # Extracting coefficients with fixed central character -/

noncomputable section

namespace Langlands.KazhdanPatterson.SphericalLattice

open Multiplicative Finset

variable {m : ℕ}
local notation "L" => Fin (m + 1) → ℤ
local notation "X" => Multiplicative (Fin (m + 1) → ℤ) →* ℂˣ

/-- Remove the common scalar shift by making the last coordinate zero. -/
def normalize (b : L) : L := fun i => b i - b (Fin.last m)

@[simp] theorem normalize_last (b : L) : normalize b (Fin.last m) = 0 := sub_self _

theorem normalize_of_last_zero {b : L} (hb : b (Fin.last m) = 0) : normalize b = b := by
  ext i
  simp [normalize, hb]

/-- A character on the whole lattice with prescribed value on the constant vector. -/
def withCenter (a : ℂˣ) (z : X) : X where
  toFun b := a ^ toAdd b (Fin.last m) * z (ofAdd (normalize (toAdd b)))
  map_one' := by simp [normalize_of_last_zero (b := (0 : L)) rfl]
  map_mul' b d := by
    have he : normalize (toAdd (b * d)) = normalize (toAdd b) + normalize (toAdd d) := by
      ext i
      simp only [normalize, toAdd_mul, Pi.add_apply]
      ring
    rw [he, ofAdd_add, map_mul z, toAdd_mul, Pi.add_apply, zpow_add, mul_mul_mul_comm]

@[simp] theorem withCenter_one (a : ℂˣ) (z : X) : withCenter a z (ofAdd 1) = a := by
  have he : normalize (1 : L) = 0 := by ext i; simp [normalize]
  change a ^ (1 : L) (Fin.last m) * z (ofAdd (normalize 1)) = a
  simp [he]

/-- Evaluation at a lattice vector, as a complex character of the parameter group. -/
def evaluation (b : L) : (X) →* ℂ where
  toFun z := z (ofAdd b)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem evaluation_injective : Function.Injective (evaluation (m := m)) := by
  intro b d h
  ext i
  let u : ℂˣ := Units.mk0 2 (by norm_num)
  let z : X := {
    toFun := fun x => u ^ toAdd x i
    map_one' := by simp
    map_mul' := by intros; simp [zpow_add] }
  have he : ((u ^ b i : ℂˣ) : ℂ) = ((u ^ d i : ℂˣ) : ℂ) := DFunLike.congr_fun h z
  have hn := congrArg norm he
  simp only [Units.val_zpow_eq_zpow_val, norm_zpow, u, Units.val_mk0, Complex.norm_ofNat] at hn
  exact zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) hn

/-- Vanishing of a finite exponential sum on a fixed central-character family implies
vanishing of each weighted sum over a class modulo scalar translation. -/
theorem sum_fiber_eq_zero {ι : Type*} (s : Finset ι) (b : ι → (L)) (c : ι → ℂ) (a : ℂˣ)
    (h : ∀ ω : X, ω (ofAdd 1) = a → ∑ i ∈ s, c i * (ω (ofAdd (b i)) : ℂ) = 0)
    (d : L) : ∑ i ∈ s.filter (fun i => normalize (b i) = d),
      c i * ((a ^ b i (Fin.last m) : ℂˣ) : ℂ) = 0 := by
  classical
  let p := fun i => normalize (b i)
  let f := fun i => c i * ((a ^ b i (Fin.last m) : ℂˣ) : ℂ)
  let g := fun t => ∑ i ∈ s.filter (fun i => p i = t), f i
  let S := insert d (s.image p)
  have hh : ∑ t ∈ S, g t • (evaluation t : (X) → ℂ) = 0 := by
    ext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hp : ∀ i ∈ s, p i ∈ S := fun i hi => mem_insert_of_mem (mem_image_of_mem p hi)
    calc
      _ = ∑ t ∈ S, ∑ i ∈ s.filter (fun i => p i = t), f i * evaluation (p i) z := by
        refine sum_congr rfl fun t _ => ?_
        unfold g
        rw [sum_mul]
        exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
      _ = ∑ i ∈ s, f i * evaluation (p i) z := sum_fiberwise_of_maps_to hp _
      _ = 0 := by
        rw [← h (withCenter a z) (withCenter_one a z)]
        refine sum_congr rfl fun i _ => ?_
        change c i * _ * (z (ofAdd (p i)) : ℂ) = c i * ((a ^ b i (Fin.last m) * z (ofAdd (p i)) : ℂˣ) : ℂ)
        rw [Units.val_mul, mul_assoc]
  exact linearIndependent_iff'.mp ((linearIndependent_monoidHom (X) ℂ).comp evaluation
    evaluation_injective) S g hh d (mem_insert_self _ _)

end Langlands.KazhdanPatterson.SphericalLattice
