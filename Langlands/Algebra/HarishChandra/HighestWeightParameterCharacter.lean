import Langlands.Algebra.HarishChandra.CartanVermaCenter
import Langlands.Algebra.HarishChandra.HarishChandraIsomorphismProof
import Langlands.Algebra.HarishChandra.InvariantEvaluation

/-! # Highest-weight parameters and Weyl orbits -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L]

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "Z" => Subalgebra.center ℂ U
local notation "tr" => fun a : U => MulOpposite.unop (vermaAntipode a)

/-- The Verma antipode acts on the commutative center as an algebra involution. -/
def vermaAntipodeCenter : Z ≃ₐ[ℂ] Z := by
  let s (z : Z) : Z := ⟨tr (z : U), vermaAntipode_unop_mem_center z⟩
  have hs : Function.Involutive s := fun z => Subtype.ext (vermaAntipode_unop_involutive z.val)
  refine
    { toFun := s
      invFun := s
      left_inv := hs
      right_inv := hs
      map_mul' := fun z z' => Subtype.ext ?_
      map_add' := fun z z' => Subtype.ext ?_
      commutes' := fun a => Subtype.ext ?_ }
  · change (vermaAntipode ((z : U) * (z' : U))).unop =
      (vermaAntipode (z : U)).unop * (vermaAntipode (z' : U)).unop
    rw [map_mul, MulOpposite.unop_mul]
    exact (Subalgebra.mem_center_iff.mp (vermaAntipode_unop_mem_center z)) (tr (z' : U))
  · change (vermaAntipode ((z : U) + (z' : U))).unop =
      (vermaAntipode (z : U)).unop + (vermaAntipode (z' : U)).unop
    rw [map_add, MulOpposite.unop_add]
  · change (vermaAntipode (algebraMap ℂ U a)).unop = algebraMap ℂ U a
    rw [AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op]

@[simp]
theorem vermaAntipodeCenter_val (z : Z) :
    (vermaAntipodeCenter z).val = tr z.val := rfl

variable [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} (hC : IsSplitCartan H)

/-- The central character of a highest weight with the positive-root half sum added. -/
def highestWeightParameterCharacter (Λ : H →ₗ[ℂ] ℂ) : Z →ₐ[ℂ] ℂ :=
  let hc := (harishChandraIsomorphism L H hC).choose
  (SymmetricAlgebra.lift (-Λ)).comp
    ((reflectionInvariantSubalgebra H).val.comp (hc.toAlgHom.comp vermaAntipodeCenter.toAlgHom))

/-- Subtracting the positive-root half sum gives the highest weight for the
chosen chamber. The Verma scalar at that weight is the parameter character. -/
theorem highestWeightParameterCharacter_eq_verma {X : H} (hX : IsRealRegular H X)
    (C : WeightBasis H) (Λ : H →ₗ[ℂ] ℂ) (z : Z) :
    highestWeightParameterCharacter hC Λ z =
      highestWeightVermaCentralCharacter hC hX (Λ - C.rho X) z := by
  have h := (harishChandraIsomorphism L H hC).choose_spec C X hX (-Λ) (vermaAntipodeCenter z)
  rw [show -Λ + C.rho X = -(Λ - C.rho X) by abel] at h
  exact eq_of_sub_mem_vermaIdeal hC hX _ _ h
    (antipode_sub_mem_vermaIdeal_centralCharacter hC hX (Λ - C.rho X) z)

/-- Equality of highest-weight parameter characters is Weyl conjugacy of the parameters. -/
theorem highestWeightParameterCharacter_eq_iff (Λ Λ' : H →ₗ[ℂ] ℂ) :
    highestWeightParameterCharacter hC Λ = highestWeightParameterCharacter hC Λ' ↔
      ∃ s : rootReflectionGroup H, s.val Λ = Λ' := by
  let : Finite (rootReflectionGroup H) := hC.finite_rootReflectionGroup
  let e := vermaAntipodeCenter.trans (harishChandraIsomorphism L H hC).choose
  have heval := invariant_evaluation_eq_iff (rootReflectionGroup H).subtype (-Λ) (-Λ')
  constructor
  · intro h
    obtain ⟨s, hs⟩ := heval.mp (fun q hq => by
      let a : reflectionInvariantSubalgebra H := ⟨q, hq⟩
      have hq' := DFunLike.congr_fun h (e.symm a)
      change SymmetricAlgebra.lift (-Λ) (e (e.symm a)).val =
        SymmetricAlgebra.lift (-Λ') (e (e.symm a)).val at hq'
      rwa [e.apply_symm_apply] at hq')
    change s.val (-Λ) = -Λ' at hs
    rw [map_neg, neg_inj] at hs
    exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩
    have hs' : s.val (-Λ) = -Λ' := by rw [map_neg, hs]
    apply AlgHom.ext
    intro z
    change SymmetricAlgebra.lift (-Λ) (e z).val = SymmetricAlgebra.lift (-Λ') (e z).val
    rw [← hs']
    exact ((e z).property s (-Λ)).symm

end Langlands.Algebra.HarishChandra
