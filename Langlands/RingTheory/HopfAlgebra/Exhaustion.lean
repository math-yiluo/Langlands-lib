import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-! # Hopf algebra structures detected on an exhausting family of Hopf algebras

Let `B` be a commutative `R`-algebra with linear maps `Δ : B → B ⊗ B`, `ε : B → R` and
`S : B → B`. Suppose that a family of algebra homomorphisms `i_j : A_j → B` from Hopf
algebras `A_j` is compatible with these maps (`Δ ∘ i_j = (i_j ⊗ i_j) ∘ Δ_j`,
`ε ∘ i_j = ε_j`, `S ∘ i_j = i_j ∘ S_j`) and that any two elements of `B` lie in the range of
a common `i_j`. Then `Δ`, `ε` and `S` satisfy the axioms of a Hopf algebra
(`hopfAlgebraOfExhaustion`). Each axiom is an identity between linear maps out of `B` (or,
for the multiplicativity of `Δ` and `ε`, out of `B × B`), and it holds on the range of `i_j`
because it holds in `A_j`.
-/

noncomputable section

universe u v w x

open TensorProduct

namespace Langlands.RingTheory.HopfAlgebra

variable {R : Type u} [CommRing R] {B : Type v} [CommRing B] [Algebra R B]
  {ι : Type x} (A : ι → Type w) [∀ j, CommRing (A j)] [∀ j, HopfAlgebra R (A j)]
  (i : ∀ j, A j →ₐ[R] B)
  (comul : B →ₗ[R] B ⊗[R] B) (counit : B →ₗ[R] R) (antipode : B →ₗ[R] B)

/-- The compatibility of linear maps `Δ`, `ε`, `S` on `B` with a family of algebra
homomorphisms `i_j : A_j → B` from Hopf algebras, and the exhaustion condition: any two
elements of `B` lie in the range of a common `i_j`. -/
structure IsHopfExhaustion : Prop where
  comul_comp : ∀ j, comul ∘ₗ (i j).toLinearMap =
    TensorProduct.map (i j).toLinearMap (i j).toLinearMap ∘ₗ Coalgebra.comul (R := R)
  counit_comp : ∀ j, counit ∘ₗ (i j).toLinearMap = Coalgebra.counit (R := R) (A := A j)
  antipode_comp : ∀ j, antipode ∘ₗ (i j).toLinearMap =
    (i j).toLinearMap ∘ₗ HopfAlgebra.antipode R (A := A j)
  exists_mem_range : ∀ b₁ b₂ : B, ∃ j, ∃ a₁ a₂ : A j, i j a₁ = b₁ ∧ i j a₂ = b₂

variable {A i comul counit antipode}

namespace IsHopfExhaustion

variable (h : IsHopfExhaustion A i comul counit antipode)
include h

theorem comul_apply (j : ι) (a : A j) :
    comul (i j a) = TensorProduct.map (i j).toLinearMap (i j).toLinearMap
      (Coalgebra.comul (R := R) a) :=
  LinearMap.congr_fun (h.comul_comp j) a

theorem counit_apply (j : ι) (a : A j) :
    counit (i j a) = Coalgebra.counit (R := R) a :=
  LinearMap.congr_fun (h.counit_comp j) a

theorem antipode_apply (j : ι) (a : A j) :
    antipode (i j a) = i j (HopfAlgebra.antipode R a) :=
  LinearMap.congr_fun (h.antipode_comp j) a

theorem exists_eq (b : B) : ∃ j, ∃ a : A j, i j a = b := by
  obtain ⟨j, a, -, ha, -⟩ := h.exists_mem_range b b
  exact ⟨j, a, ha⟩

theorem assoc_rTensor_map (j : ι) (t : A j ⊗[R] A j) :
    TensorProduct.assoc R B B B (comul.rTensor B
        (TensorProduct.map (i j).toLinearMap (i j).toLinearMap t)) =
      TensorProduct.map (i j).toLinearMap
        (TensorProduct.map (i j).toLinearMap (i j).toLinearMap)
        (TensorProduct.assoc R _ _ _ ((Coalgebra.comul (R := R) (A := A j)).rTensor (A j) t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      h.comul_apply]
    induction (Coalgebra.comul (R := R) x) using TensorProduct.inductionOn with
    | tmul a b => simp
    | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]
  | add s t hs ht => simp only [map_add, hs, ht]

theorem lTensor_map (j : ι) (t : A j ⊗[R] A j) :
    comul.lTensor B (TensorProduct.map (i j).toLinearMap (i j).toLinearMap t) =
      TensorProduct.map (i j).toLinearMap
        (TensorProduct.map (i j).toLinearMap (i j).toLinearMap)
        ((Coalgebra.comul (R := R) (A := A j)).lTensor (A j) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
      h.comul_apply]
  | add s t hs ht => simp only [map_add, hs, ht]

theorem rTensor_counit_map (j : ι) (t : A j ⊗[R] A j) :
    counit.rTensor B (TensorProduct.map (i j).toLinearMap (i j).toLinearMap t) =
      (i j).toLinearMap.lTensor R ((Coalgebra.counit (R := R) (A := A j)).rTensor (A j) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [h.counit_apply]
  | add s t hs ht => simp only [map_add, hs, ht]

theorem lTensor_counit_map (j : ι) (t : A j ⊗[R] A j) :
    counit.lTensor B (TensorProduct.map (i j).toLinearMap (i j).toLinearMap t) =
      (i j).toLinearMap.rTensor R ((Coalgebra.counit (R := R) (A := A j)).lTensor (A j) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [h.counit_apply]
  | add s t hs ht => simp only [map_add, hs, ht]

theorem mul_rTensor_antipode_map (j : ι) (t : A j ⊗[R] A j) :
    LinearMap.mul' R B (antipode.rTensor B
        (TensorProduct.map (i j).toLinearMap (i j).toLinearMap t)) =
      i j (LinearMap.mul' R (A j) ((HopfAlgebra.antipode R (A := A j)).rTensor (A j) t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [h.antipode_apply]
  | add s t hs ht => simp only [map_add, hs, ht]

theorem mul_lTensor_antipode_map (j : ι) (t : A j ⊗[R] A j) :
    LinearMap.mul' R B (antipode.lTensor B
        (TensorProduct.map (i j).toLinearMap (i j).toLinearMap t)) =
      i j (LinearMap.mul' R (A j) ((HopfAlgebra.antipode R (A := A j)).lTensor (A j) t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [h.antipode_apply]
  | add s t hs ht => simp only [map_add, hs, ht]

end IsHopfExhaustion

/-- The coalgebra structure with comultiplication `comul` and counit `counit`, for an
exhausting compatible family of Hopf algebras. -/
abbrev coalgebraOfExhaustion (h : IsHopfExhaustion A i comul counit antipode) :
    Coalgebra R B where
  comul := comul
  counit := counit
  coassoc := LinearMap.ext fun b => by
    obtain ⟨j, a, rfl⟩ := h.exists_eq b
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h.comul_apply, h.assoc_rTensor_map,
      h.lTensor_map, Coalgebra.coassoc_apply]
  rTensor_counit_comp_comul := LinearMap.ext fun b => by
    obtain ⟨j, a, rfl⟩ := h.exists_eq b
    simp only [LinearMap.comp_apply, h.comul_apply, h.rTensor_counit_map,
      Coalgebra.rTensor_counit_comul, LinearMap.lTensor_tmul, TensorProduct.mk_apply,
      AlgHom.toLinearMap_apply]
  lTensor_counit_comp_comul := LinearMap.ext fun b => by
    obtain ⟨j, a, rfl⟩ := h.exists_eq b
    simp only [LinearMap.comp_apply, h.comul_apply, h.lTensor_counit_map,
      Coalgebra.lTensor_counit_comul, LinearMap.rTensor_tmul, TensorProduct.mk_apply,
      LinearMap.flip_apply, AlgHom.toLinearMap_apply]

/-- The bialgebra structure with comultiplication `comul` and counit `counit`, for an
exhausting compatible family of Hopf algebras. -/
abbrev bialgebraOfExhaustion (h : IsHopfExhaustion A i comul counit antipode) : Bialgebra R B :=
  letI := coalgebraOfExhaustion h
  Bialgebra.mk' R B
    (by
      obtain ⟨j, a, -⟩ := h.exists_eq 1
      change counit 1 = 1
      rw [← map_one (i j), h.counit_apply, Bialgebra.counit_one])
    (fun {b₁ b₂} => by
      obtain ⟨j, a₁, a₂, rfl, rfl⟩ := h.exists_mem_range b₁ b₂
      change counit (i j a₁ * i j a₂) = counit (i j a₁) * counit (i j a₂)
      rw [← map_mul, h.counit_apply, h.counit_apply, h.counit_apply, Bialgebra.counit_mul])
    (by
      obtain ⟨j, a, -⟩ := h.exists_eq 1
      change comul 1 = 1
      rw [← map_one (i j), h.comul_apply, Bialgebra.comul_one]
      exact map_one (Algebra.TensorProduct.map (i j) (i j)))
    (fun {b₁ b₂} => by
      obtain ⟨j, a₁, a₂, rfl, rfl⟩ := h.exists_mem_range b₁ b₂
      change comul (i j a₁ * i j a₂) = comul (i j a₁) * comul (i j a₂)
      rw [← map_mul, h.comul_apply, h.comul_apply, h.comul_apply, Bialgebra.comul_mul]
      exact map_mul (Algebra.TensorProduct.map (i j) (i j)) _ _)

/-- The Hopf algebra structure with comultiplication `comul`, counit `counit` and antipode
`antipode`, for an exhausting compatible family of Hopf algebras. -/
abbrev hopfAlgebraOfExhaustion (h : IsHopfExhaustion A i comul counit antipode) :
    HopfAlgebra R B :=
  letI := bialgebraOfExhaustion h
  { antipode := antipode
    mul_antipode_rTensor_comul := LinearMap.ext fun b => by
      obtain ⟨j, a, rfl⟩ := h.exists_eq b
      change LinearMap.mul' R B (antipode.rTensor B (comul (i j a))) =
        algebraMap R B (counit (i j a))
      rw [h.comul_apply, h.mul_rTensor_antipode_map, HopfAlgebra.mul_antipode_rTensor_comul_apply,
        h.counit_apply, AlgHom.commutes]
    mul_antipode_lTensor_comul := LinearMap.ext fun b => by
      obtain ⟨j, a, rfl⟩ := h.exists_eq b
      change LinearMap.mul' R B (antipode.lTensor B (comul (i j a))) =
        algebraMap R B (counit (i j a))
      rw [h.comul_apply, h.mul_lTensor_antipode_map, HopfAlgebra.mul_antipode_lTensor_comul_apply,
        h.counit_apply, AlgHom.commutes] }

theorem hopfAlgebraOfExhaustion_comul (h : IsHopfExhaustion A i comul counit antipode) :
    (hopfAlgebraOfExhaustion h).comul = comul :=
  rfl

theorem hopfAlgebraOfExhaustion_counit (h : IsHopfExhaustion A i comul counit antipode) :
    (hopfAlgebraOfExhaustion h).counit = counit :=
  rfl

theorem hopfAlgebraOfExhaustion_antipode (h : IsHopfExhaustion A i comul counit antipode) :
    (hopfAlgebraOfExhaustion h).antipode = antipode :=
  rfl

end Langlands.RingTheory.HopfAlgebra
