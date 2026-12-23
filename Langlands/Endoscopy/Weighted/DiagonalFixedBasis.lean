import Langlands.Endoscopy.Weighted.DiagonalMarkedJets
import Langlands.LinearAlgebra.GaloisVectorDescent

/-! # A fixed basis for the coefficients at any branch -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open Ngo InvariantCoordinates

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} {P : DiagonalPencil k K n} {s : Bool}

local notation "G" => Gal(K/k) × rootsOfUnity n K

namespace FibrePoint
variable (o : P.FibrePoint s)

/-- Galois subgroup preserving the deck orbit of `o`. -/
def decomposition : Subgroup Gal(K/k) where
  carrier := {σ | ∃ ξ, o.move (σ, ξ) = o}
  one_mem' := ⟨1, o.move_one⟩
  mul_mem' := by
    rintro σ τ ⟨ξ, hξ⟩ ⟨η, hη⟩
    refine ⟨ξ * η, ?_⟩
    exact (o.move_mul (σ, ξ) (τ, η)).trans (by rw [hη, hξ])
  inv_mem' := by
    rintro σ ⟨ξ, hξ⟩
    refine ⟨ξ⁻¹, ?_⟩
    have he := o.move_mul ((σ, ξ) : G)⁻¹ (σ, ξ)
    rw [inv_mul_cancel, move_one, hξ] at he
    exact he.symm

variable [NeZero n]

/-- The unique lift of an element of the decomposition group fixing `o`. -/
def liftDecomposition : o.decomposition →* (Gal(K/k) × rootsOfUnity n K) where
  toFun σ := (σ.val, Classical.choose σ.property)
  map_one' := o.stabilizer_ext (Classical.choose_spec (1 : o.decomposition).property)
    o.move_one rfl
  map_mul' σ τ := by
    refine o.stabilizer_ext (Classical.choose_spec (σ * τ).property) ?_ rfl
    rw [move_mul, Classical.choose_spec τ.property, Classical.choose_spec σ.property]

theorem move_liftDecomposition (σ : o.decomposition) : o.move (o.liftDecomposition σ) = o :=
  Classical.choose_spec σ.property

theorem liftDecomposition_eq {g : G} (hg : o.move g = o) :
    o.liftDecomposition ⟨g.1, g.2, hg⟩ = g :=
  o.stabilizer_ext (o.move_liftDecomposition _) hg rfl

end FibrePoint

variable {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {D : RootDatum ι U V}
  [Module.Free ℤ U] [Module.Finite ℤ U] (T : ToralGenerators k D)
  (δ : rootsOfUnity n K →* D.Aut)

local notation "I" => Fin (Module.finrank ℤ U)

/-- The base-linear map underlying the semilinear action on coefficients. -/
def carryLinear (g : Gal(K/k) × rootsOfUnity n K) :
    Module.End k (Fin (Module.finrank ℤ U) → K) where
  toFun := carry T δ g
  map_add' v w := by
    funext i
    simp [carry, smul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    funext i
    simp only [carry, Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ => smul_comm _ _ _

omit [Finite k] [Finite K] in
theorem carry_smul (g : G) (a : K) (v : I → K) :
    carry T δ g (a • v) = g.1 a • carry T δ g v := by
  funext i
  simp only [carry, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [← mul_smul_comm]

variable {T δ} [NeZero n]

/-- Coefficient vectors fixed by the stabilizer of the branch contain a basis. -/
theorem FibrePoint.exists_fixed_basis (o : P.FibrePoint s) (h : LinearAction T δ) :
    ∃ (J : Set (I → K)) (b : Module.Basis J K (I → K)),
      ∀ i (g : G), o.move g = o → carry T δ g (b i) = b i := by
  obtain ⟨J, b, hb⟩ := Langlands.LinearAlgebra.GaloisVectorDescent.exists_fixed_basis
    o.decomposition (fun σ => (carryLinear T δ (o.liftDecomposition σ)).toAddMonoidHom)
    (fun v => by change carry T δ (o.liftDecomposition 1) v = v; rw [map_one, carry_one])
    (fun σ τ v => by
      change carry T δ (o.liftDecomposition (σ * τ)) v = _
      rw [map_mul, carry_mul h]
      rfl)
    (fun σ a v => carry_smul T δ (o.liftDecomposition σ) a v)
  refine ⟨J, b, fun i g hg => ?_⟩
  have he := hb i ⟨g.1, g.2, hg⟩
  rw [o.liftDecomposition_eq hg] at he
  exact he

end Langlands.Endoscopy.Weighted.DiagonalPencil
