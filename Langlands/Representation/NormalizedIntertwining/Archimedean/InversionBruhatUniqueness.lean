import Langlands.Representation.NormalizedIntertwining.Archimedean.TransferCombinatorics

/-! # Uniqueness of the inversion coordinates modulo the upper triangular group -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.GeneralLinear.BlockShape

variable {F : Type} [RCLike F] {N : ℕ}

/-- An element of `U ∩ τ U⁻ τ⁻¹` whose conjugate by the inverse Tits lift of `τ` is upper
triangular is the identity. -/
theorem eq_one_of_mem_inversionUnipotent_of_isUpperTriangular {τ : Equiv.Perm (Fin N)}
    {m : Langlands.GeneralLinear N F} (hm : m ∈ inversionUnipotent F τ)
    (hup : (((titsLift F τ)⁻¹ * m * titsLift F τ : Langlands.GeneralLinear N F) :
      Matrix (Fin N) (Fin N) F).IsUpperTriangular) : m = 1 := by
  set P := permutation N F τ with hP
  set S := titsSign F τ with hS
  have hL : P⁻¹ * m * P ∈ lowerUnipotent N F := by
    have h := hm.2
    change permutation N F τ⁻¹ * m * (permutation N F τ⁻¹)⁻¹ ∈ lowerUnipotent N F at h
    rwa [map_inv, inv_inv] at h
  have hSdiag : (S : Matrix (Fin N) (Fin N) F).IsUpperTriangular :=
    Matrix.blockTriangular_diagonal _
  have hSinvdiag : ((S⁻¹ : Langlands.GeneralLinear N F) :
      Matrix (Fin N) (Fin N) F).IsUpperTriangular :=
    Matrix.blockTriangular_diagonal _
  have hconj : P⁻¹ * m * P = S * ((titsLift F τ)⁻¹ * m * titsLift F τ) * S⁻¹ := by
    simp only [titsLift, ← hP, ← hS, mul_inv_rev]
    group
  have hLup : ((P⁻¹ * m * P : Langlands.GeneralLinear N F) :
      Matrix (Fin N) (Fin N) F).IsUpperTriangular := by
    rw [hconj, Units.val_mul, Units.val_mul]
    exact (hSdiag.mul hup).mul hSinvdiag
  have hL1 : P⁻¹ * m * P = 1 := by
    rw [mem_lowerUnipotent_iff] at hL
    refine Matrix.GeneralLinearGroup.ext fun i j => ?_
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [hL.1 i j hij, Units.val_one, Matrix.one_apply_ne hij.ne]
    · rw [hL.2 i, Units.val_one, Matrix.one_apply_eq]
    · rw [hLup hij, Units.val_one, Matrix.one_apply_ne hij.ne']
  calc m = P * (P⁻¹ * m * P) * P⁻¹ := by group
    _ = 1 := by rw [hL1, mul_one, mul_inv_cancel]

variable (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))

/-- The archimedean `n(x)` lies in `U ∩ τ U⁻ τ⁻¹` for `τ = B.blockPermutation σ⁻¹`. -/
theorem inversionRadical_mem_inversionUnipotent (x : InversionCoordinates B σ → F) :
    inversionRadical F B σ x ∈ inversionUnipotent F (B.blockPermutation σ⁻¹) := by
  rw [← inversionRadical_piCongrLeft]
  exact Subtype.property _

/-- `x ↦ n(x)` is injective. -/
theorem inversionRadical_injective : Function.Injective (inversionRadical F B σ) := by
  intro x x' h
  rw [← inversionRadical_piCongrLeft, ← inversionRadical_piCongrLeft] at h
  exact (MeasurableEquiv.piCongrLeft (fun _ => F) _).injective
    ((inversionCoordinates _).symm.injective (Subtype.ext h))

/-- **Bruhat uniqueness.** If `(w⁻¹ n(x)) (w⁻¹ n(x'))⁻¹` is upper triangular, then `x = x'`. -/
theorem eq_of_isUpperTriangular_weyl_inversionRadical {x x' : InversionCoordinates B σ → F}
    (h : ((((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x) *
      ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x')⁻¹ :
        Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F).IsUpperTriangular) :
    x = x' := by
  set m := inversionRadical F B σ x * (inversionRadical F B σ x')⁻¹ with hm
  have hmem : m ∈ inversionUnipotent F (B.blockPermutation σ⁻¹) :=
    Subgroup.mul_mem _ (inversionRadical_mem_inversionUnipotent B σ x)
      (Subgroup.inv_mem _ (inversionRadical_mem_inversionUnipotent B σ x'))
  have hconj : ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x) *
      ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x')⁻¹ =
      (titsLift F (B.blockPermutation σ⁻¹))⁻¹ * m * titsLift F (B.blockPermutation σ⁻¹) := by
    simp only [weylRepresentative, hm, mul_inv_rev, inv_inv]
    group
  rw [hconj] at h
  have h1 := eq_one_of_mem_inversionUnipotent_of_isUpperTriangular hmem h
  rw [hm, mul_inv_eq_one] at h1
  exact inversionRadical_injective B σ h1

end Langlands.NormalizedIntertwining.Archimedean
