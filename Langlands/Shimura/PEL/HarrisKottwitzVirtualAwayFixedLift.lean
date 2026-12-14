import Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayUnitNorm
import Mathlib.RingTheory.Flat.Basic

/-! # Lifting conjugation-fixed away units through the norm almost everywhere -/

noncomputable section

open scoped TensorProduct NumberField
open Filter Langlands.Global

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualAway

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {T S : Type} [Field T] [Field S] [NumberField T] [NumberField S] [Algebra T S]
  (σ : S →ₐ[ℚ] S) (hi : Function.Involutive σ)
  (hT : ∀ s, σ s = s ↔ ∃ t : T, algebraMap T S t = s)

section Descent

variable {R : Type} [CommRing R] [Algebra ℚ R]
local notation "ι" => Algebra.TensorProduct.map (AlgHom.id R R) (IsScalarTower.toAlgHom ℚ T S)
local notation "c" => Algebra.TensorProduct.map (AlgHom.id R R) σ

include hi hT in
private theorem descend_element (x : R ⊗[ℚ] S) (hx : c x = x) :
    ∃ a : R ⊗[ℚ] T, ι a = x := by
  have trace (y : R ⊗[ℚ] S) : ∃ b : R ⊗[ℚ] T, ι b = y + c y := by
    induction y using TensorProduct.inductionOn with
    | tmul r s =>
      obtain ⟨t, ht⟩ := (hT (s + σ s)).mp (by rw [map_add, hi s, add_comm])
      refine ⟨r ⊗ₜ[ℚ] t, ?_⟩
      change r ⊗ₜ[ℚ] algebraMap T S t = r ⊗ₜ[ℚ] s + r ⊗ₜ[ℚ] σ s
      rw [ht, TensorProduct.tmul_add]
    | add y z hy hz =>
      obtain ⟨a, ha⟩ := hy
      obtain ⟨b, hb⟩ := hz
      exact ⟨a + b, by rw [map_add, ha, hb, map_add, add_add_add_comm]⟩
  obtain ⟨b, hb⟩ := trace x
  refine ⟨(2 : ℚ)⁻¹ • b, ?_⟩
  rw [← IsScalarTower.algebraMap_smul R (2 : ℚ)⁻¹ b, map_smul,
    IsScalarTower.algebraMap_smul, hb, hx, ← two_smul ℚ x, inv_smul_smul₀ two_ne_zero]

include hi hT in
theorem descend_unit (u : (R ⊗[ℚ] S)ˣ) (hu : c u.val = u.val) :
    ∃ a : (R ⊗[ℚ] T)ˣ, ι a.val = u.val := by
  have hinj : Function.Injective ι := by
    let j := IsScalarTower.toAlgHom ℚ T S
    exact Module.Flat.lTensor_preserves_injective_linearMap (M := R) j.toLinearMap j.injective
  have hv : c u.inv = u.inv := by
    apply u.isUnit.mul_right_cancel
    rw [← hu, ← map_mul, Units.inv_val, map_one, hu, Units.inv_val]
  obtain ⟨x, hx⟩ := descend_element σ hi hT _ hu
  obtain ⟨y, hy⟩ := descend_element σ hi hT _ hv
  have hxy : x * y = 1 := hinj (by rw [map_mul, hx, hy, Units.val_inv, map_one])
  exact ⟨⟨x, y, hxy, by rw [mul_comm, hxy]⟩, hx⟩

end Descent

variable {p : ℕ}
local notation "Af" => PrimeToFiniteAdeles p
local notation "C" => Algebra.TensorProduct.map (AlgHom.id Af Af) σ

include hi hT in
theorem exists_cofinite_fixed_lift (hp : p ≠ 0) (hne : ∃ t, σ t ≠ t)
    (u : (Af ⊗[ℚ] S)ˣ) (hu : C u.val = u.val) :
    ∃ z : Af ⊗[ℚ] S, ∀ᶠ w : PrimeToFinitePlace p in cofinite,
      component w (C z * z) = component w u.val := by
  obtain ⟨a, ha⟩ := descend_unit σ hi hT u hu
  obtain ⟨t, ht⟩ := hne
  let l := σ t - t
  have hl : σ l = -l := by simp [l, hi t]
  obtain ⟨d, hd⟩ := (hT (l ^ 2)).mp (by rw [map_pow, hl, neg_sq])
  have hd0 : d ≠ 0 := by
    intro h
    rw [h, map_zero] at hd
    exact (pow_ne_zero 2 (sub_ne_zero.mpr ht)) hd.symm
  obtain ⟨x, y, hxy⟩ := exists_away_binary_norm hp d hd0 a
  let j := IsScalarTower.toAlgHom ℚ T S
  let i := Algebra.TensorProduct.map (AlgHom.id Af Af) j
  let c := Algebra.TensorProduct.map (AlgHom.id Af Af) σ
  have hc (z : Af ⊗[ℚ] T) : c (i z) = i z := by
    induction z using TensorProduct.inductionOn with
    | tmul b u => exact congrArg (TensorProduct.tmul ℚ b) ((hT _).mpr ⟨u, rfl⟩)
    | add x y hx hy => simp only [map_add, hx, hy]
  let l' : Af ⊗[ℚ] S := 1 ⊗ₜ[ℚ] l
  have hcl : c l' = -l' := by
    change (1 : Af) ⊗ₜ[ℚ] σ l = -((1 : Af) ⊗ₜ[ℚ] l)
    rw [hl, TensorProduct.tmul_neg]
  have hid : i ((1 : Af) ⊗ₜ[ℚ] d) = l' ^ 2 := by
    change (1 : Af) ⊗ₜ[ℚ] algebraMap T S d = l' ^ 2
    rw [hd, sq, show l' = (1 : Af) ⊗ₜ[ℚ] l from rfl, sq, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul]
  let z := i x + l' * i y
  have hz : c z * z = i (x ^ 2 - ((1 : Af) ⊗ₜ[ℚ] d) * y ^ 2) := by
    dsimp only [z]
    rw [map_add, map_mul, hc, hc, hcl, map_sub, map_pow, map_mul, map_pow, hid]
    ring
  refine ⟨z, ?_⟩
  filter_upwards [hxy] with w hw
  rw [hz, ← ha, component_map, component_map, hw]

/-- A norm lift of a fixed away unit outside a finite set of places. -/
def fixedLift (hp : p ≠ 0) (hne : ∃ t, σ t ≠ t)
    (u : (Af ⊗[ℚ] S)ˣ) (hu : C u.val = u.val) :
    {z : Af ⊗[ℚ] S // ∀ᶠ w : PrimeToFinitePlace p in cofinite,
      component w (C z * z) = component w u.val} :=
  ⟨(exists_cofinite_fixed_lift σ hi hT hp hne u hu).choose,
    (exists_cofinite_fixed_lift σ hi hT hp hne u hu).choose_spec⟩

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualAway
