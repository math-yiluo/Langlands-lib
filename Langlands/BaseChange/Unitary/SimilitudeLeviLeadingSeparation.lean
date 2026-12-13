import Langlands.BaseChange.SatakeCharacter
import Langlands.Representation.TensorProduct.ProductFunctionEvaluation

/-! # Separation by Satake characters of the leading factors -/

noncomputable section

set_option autoImplicit false

open Langlands.Unramified
open scoped BigOperators TensorProduct

namespace Langlands.BaseChange.Unitary

variable {p : ℕ} [Fact p.Prime] (K : PadicField p)

/-- Eigenvalues together with a Satake character at those eigenvalues. -/
abbrev SatakeParameter (r : ℕ) :=
  Σ z : Eigenvalues (r + 1), {ω : SphericalHeckeAlgebra K r →ₐ[ℂ] ℂ // IsSatakeCharacter K r z ω}

/-- Evaluate a spherical Hecke function at each Satake character. -/
def satakeEvaluation (r : ℕ) :
    SphericalHeckeAlgebra K r →ₗ[ℂ] (SatakeParameter K r → ℂ) where
  toFun f z := z.2.val f
  map_add' f g := funext fun z => map_add z.2.val f g
  map_smul' c f := funext fun z => map_smul z.2.val c f

/-- Satake evaluation separates spherical Hecke functions. -/
theorem satakeEvaluation_injective (r : ℕ) :
    Function.Injective (satakeEvaluation K r) := by
  intro a b h
  apply sub_eq_zero.mp
  apply (satakeCharacter p K r).2
  intro z ω hω
  have he : ω a = ω b := congrFun h ⟨z, ω, hω⟩
  rw [map_sub, he, sub_self]

/-- Equality of finite sums of products of spherical Satake values implies
the corresponding equality with arbitrary linear evaluations on the factors. -/
theorem eq_sum_product_of_satake
    {ι I J : Type*} [Fintype ι] [Fintype I] [Fintype J] (r : ι → ℕ)
    (c : I → ℂ) (d : J → ℂ)
    (a : I → ∀ i, SphericalHeckeAlgebra K (r i))
    (b : J → ∀ i, SphericalHeckeAlgebra K (r i))
    (h : ∀ (z : ∀ i, Eigenvalues (r i + 1))
      (ω : ∀ i, SphericalHeckeAlgebra K (r i) →ₐ[ℂ] ℂ),
        (∀ i, IsSatakeCharacter K (r i) (z i) (ω i)) →
        (∑ j, c j * ∏ i, ω i (a j i)) = ∑ j, d j * ∏ i, ω i (b j i))
    (ε : ∀ i, SphericalHeckeAlgebra K (r i) →ₗ[ℂ] ℂ) :
    (∑ j, c j * ∏ i, ε i (a j i)) = ∑ j, d j * ∏ i, ε i (b j i) := by
  have ht : (∑ j, c j • PiTensorProduct.tprod ℂ (a j)) =
      ∑ j, d j • PiTensorProduct.tprod ℂ (b j) := by
    apply functionTensorEvaluation_injective (fun i => satakeEvaluation K (r i))
      (fun i => satakeEvaluation_injective K (r i))
    funext z
    simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      functionTensorEvaluation_tprod, satakeEvaluation, LinearMap.coe_mk, AddHom.coe_mk] using
      h (fun i => (z i).1) (fun i => (z i).2.val) (fun i => (z i).2.property)
  have he := congrArg (PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra ℂ ι ℂ).compLinearMap ε)) ht
  simpa only [map_sum, map_smul, smul_eq_mul, PiTensorProduct.lift.tprod,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply] using he

end Langlands.BaseChange.Unitary
