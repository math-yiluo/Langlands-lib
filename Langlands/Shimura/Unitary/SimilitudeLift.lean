import Langlands.Shimura.Unitary.Similitude
import Mathlib.RingTheory.Flat.Basic

/-! # Lifting similitudes along compatible ring embeddings -/

set_option autoImplicit false
noncomputable section

open CategoryTheory
open scoped TensorProduct
universe u

namespace Langlands.Shimura.AlgebraInvolution

variable {R S A B : Type u} [CommRing R] [CommRing S] [Ring A] [Ring B]
  [Algebra R A] [Algebra S B] (σ : AlgebraInvolution R A) (τ : AlgebraInvolution S B)
  (f : A →+* B) (s : R →+* S) (hf : ∀ a, f (σ a) = τ (f a))
  (hs : ∀ r, f (algebraMap R A r) = algebraMap S B (s r))
  (hi : Function.Injective f) (g : τ.similitudes) (a : A) (r : Rˣ)
  (ha : f a = g.val.1.val) (hr : s r.val = g.val.2.val)

/-- The similitude relation supplies the inverse of the lifted element. -/
def liftSimilitude : σ.similitudes := by
  have he := (τ.mem_similitudes_iff g.val).mp g.property
  let y := σ a * algebraMap R A (r⁻¹ : Rˣ).val
  have hy : f y = (g.val.1⁻¹ : Bˣ).val := by
    apply Units.eq_inv_of_mul_eq_one_left
    unfold y
    rw [_root_.map_mul, hf, ha, hs, ← mul_assoc, he, ← hr,
      ← _root_.map_mul, ← _root_.map_mul, Units.mul_inv, _root_.map_one, _root_.map_one]
  let x : Aˣ := ⟨a, y, hi (by rw [_root_.map_mul, ha, hy, Units.mul_inv, _root_.map_one]),
    hi (by rw [_root_.map_mul, ha, hy, Units.inv_mul, _root_.map_one])⟩
  refine ⟨(x, r), (σ.mem_similitudes_iff _).mpr ?_⟩
  change a * σ a = algebraMap R A r.val
  apply hi
  rw [_root_.map_mul, hf, ha, hs, hr, he]

include hi in
theorem mem_range_map_iff_lifts :
    g ∈ (σ.map τ f s hf hs).range ↔
    (∃ x, f x = g.val.1.val) ∧ (∃ t : Rˣ, s t.val = g.val.2.val) := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨⟨x.val.1.val,rfl⟩, ⟨x.val.2,rfl⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨t,ht⟩⟩
    exact ⟨liftSimilitude σ τ f s hf hs hi g x t hx ht,
      Subtype.ext (Prod.ext (Units.ext hx) (Units.ext ht))⟩

variable [Algebra R S]

theorem mem_range_baseChangeMap_iff [Module.Flat R A] (hi : Function.Injective (algebraMap R S))
    (g : (σ.baseChange S).similitudes) :
    g ∈ (σ.baseChangeMap (CommAlgCat.ofHom (Algebra.ofId R S))).range ↔
    (∃ x : R ⊗[R] A, changeCoefficients (Algebra.ofId R S) x = g.val.1.val) ∧
      (∃ t : Rˣ, algebraMap R S t.val = g.val.2.val) := by
  have hj : Function.Injective (changeCoefficients (A := A) (Algebra.ofId R S)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := A) (Algebra.linearMap R S) hi
  exact mem_range_map_iff_lifts (σ.baseChange R) (σ.baseChange S)
    (changeCoefficients (A := A) (Algebra.ofId R S)).toRingHom (algebraMap R S)
    (σ.changeCoefficients_involution (Algebra.ofId R S))
    (changeCoefficients_scalar (Algebra.ofId R S)) hj g

end Langlands.Shimura.AlgebraInvolution
