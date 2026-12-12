import Langlands.BaseChange.Unitary.SimilitudeFieldLevelTopology

/-! # The matrix order as a similitude algebra -/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura

namespace Langlands.BaseChange.Unitary.SimilitudeModel

universe r u v

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{u, v} S n) (O : Subring S)
  (hO : ∀ s : S, HasCompactPowers s ↔ s ∈ O)

/-- The order of integral matrices contains the scalar matrices of integral multipliers. -/
def integralScalarMatrix : O →+* C.unitary.order :=
  (C.scalarMatrix.comp O.subtype).codRestrict C.unitary.order (fun s => by
    have hs := ((hO (s : S)).mpr s.property).map C.scalar.toMonoidHom
      C.scalar_closedEmbedding.continuous
    have h (w : C.unitary.W) := (HasCompactPowers.iff_mem_integers (C.unitary.localData w) _).mp
      ((HasCompactPowers.pi_iff _).mp hs w)
    intro w i j
    change C.scalarMatrix (s : S) w i j ∈ (C.unitary.localData w).Integers
    rw [C.scalarMatrix_apply]
    split
    · exact h w
    · exact zero_mem _)

/-- The integral matrix order is an algebra over the integral scalar ring. -/
@[instance_reducible] def integralMatrixAlgebra : Algebra O C.unitary.order :=
  (C.integralScalarMatrix O hO).toAlgebra' fun s A =>
    Subtype.ext (Algebra.commutes (s : S) (A : C.unitary.R))

/-- The adjoint restricts to the integral matrix order. -/
def integralAdjoint :
    letI := C.integralMatrixAlgebra O hO
    AlgebraInvolution O C.unitary.order :=
  letI := C.integralMatrixAlgebra O hO
  { linear :=
      { toFun := fun A => ⟨C.adjoint A, C.unitary.involution_mem_order A.property⟩
        map_add' := fun A B => Subtype.ext (C.adjoint.apply_add A B)
        map_smul' := fun s A => Subtype.ext (C.adjoint.apply_smul (s : S) (A : C.unitary.R)) }
    map_one := Subtype.ext C.adjoint.apply_one
    map_mul := fun A B => Subtype.ext (C.adjoint.apply_mul A B)
    involutive := fun A => Subtype.ext (C.adjoint.apply_apply A) }

/-- Scalar and matrix inclusions give the homomorphism on similitudes of the order. -/
def integralInclusion :
    letI := C.integralMatrixAlgebra O hO
    (C.integralAdjoint O hO).similitudes →* C.G :=
  letI := C.integralMatrixAlgebra O hO
  (C.integralAdjoint O hO).map C.adjoint C.unitary.order.subtype O.subtype
    (fun _ => rfl) (fun _ => rfl)

end Langlands.BaseChange.Unitary.SimilitudeModel
