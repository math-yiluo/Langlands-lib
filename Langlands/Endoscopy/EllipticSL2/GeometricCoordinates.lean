import Langlands.Endoscopy.EllipticSL2.Scheme
import Langlands.Endoscopy.EllipticSL2.Splitting
import Langlands.Endoscopy.LocalDuality.QuadraticBoundary

/-! # Geometric eigenvalues of the quadratic norm-one torus -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.EllipticSL2

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality Opposite
open ClassFieldTheory.Global.TensorUnitShapiro Matrix.SpecialLinearGroup
open scoped _root_.CategoryTheory.MonObj TensorProduct MatrixGroups QuadraticAlgebra

variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
  {d : F} [Fact (¬ IsSquare d)]

local notation "A" => CommRingCat.of F
local notation "R" => CommAlgCat.of F K
local notation "T" => WeilGm.normOne A (Extension d)
local notation "inc" => affinePointsTarget T (WeilGm.normOneι A (Extension d)) R

omit [CharZero F] [Fact (¬ IsSquare d)] in
theorem affineTensor_expand (x : affinePoints (T) R) :
    (WeilGm.affineUnitsEquiv A (Extension d) R (inc x)).val =
      1 ⊗ₜ[F] (affineTorusEquiv d R x).val.val.re + ω ⊗ₜ[F] (affineTorusEquiv d R x).val.val.im := by
  let X := (algSpec A).obj (op R)
  let e := Corepresented.affineSectionsAlgEquiv («R» := A) R
  have h := Corepresented.map_affineSectionsIso_pointsEquiv (WeilGm.functor A (Extension d))
    (WeilGm.corepresentableBy A (Extension d)) R (inc x)
  change Units.map (Algebra.TensorProduct.lTensor (S := Extension d) (Extension d)
    e.toAlgHom).toMonoidHom (WeilGm.normOnePointsEquiv A (Extension d) X x).val =
      WeilGm.affineUnitsEquiv A (Extension d) R (inc x) at h
  rw [← h]
  change Algebra.TensorProduct.lTensor (S := Extension d) (Extension d) e.toAlgHom
    (WeilGm.normOnePointsEquiv A (Extension d) X x).val.val = _
  rw [schemePointsEquiv_expand, map_add]
  change _ = 1 ⊗ₜ[F] (mapTorusOfEq e.toRingEquiv.toRingHom (e.commutes d)
    (schemePointsEquiv d X x)).val.val.re + ω ⊗ₜ[F] (mapTorusOfEq e.toRingEquiv.toRingHom
      (e.commutes d) (schemePointsEquiv d X x)).val.val.im
  rw [mapTorusOfEq_re, mapTorusOfEq_im]
  rfl

variable [IsSepClosure F K] (τ : Extension d →ₐ[F] K)

/-- The coordinate at the chosen embedding of the quadratic field, on geometric
points of the norm-one torus. -/
def geometricEigenvalue : affinePoints (T) R →* Kˣ :=
  (Pi.evalMonoidHom _ τ).comp ((splitWeilPoint F (Extension d) K τ).toMonoidHom.comp inc)

theorem geometricEigenvalue_eq (x : affinePoints (T) R) :
    (geometricEigenvalue τ x : K) =
      (affineTorusEquiv d R x).val.val.re + (affineTorusEquiv d R x).val.val.im * τ ω := by
  let : Algebra (Extension d) K := τ.toRingHom.toAlgebra
  let : IsScalarTower F (Extension d) K := IsScalarTower.of_algebraMap_eq' τ.comp_algebraMap.symm
  change tensorEmbeddingEquiv F (Extension d) K
    (WeilGm.affineUnitsEquiv A (Extension d) R (inc x)).val τ = _
  rw [affineTensor_expand, map_add, Pi.add_apply, tensorEmbeddingEquiv_tmul,
    tensorEmbeddingEquiv_tmul, map_one, mul_one]

theorem eigenbasis_diagonalizes_geometric [CharZero K] (x : affinePoints (T) R) :
    let g := eigenbasis (τ ω) (eval_omega_ne_zero τ)
    g⁻¹ * SpecialLinear.affinePointsEquiv (Fin 2) A R (x ≫ (schemeEmbed d).hom.hom) * g =
      diag2 (geometricEigenvalue τ x : K) (geometricEigenvalue τ x).ne_zero := by
  intro g
  have hi := geometricEigenvalue_eq τ x⁻¹
  rw [map_inv, Units.val_inv_eq_inv_val, map_inv, torus_inv_val] at hi
  rw [affinePointsEquiv_schemeEmbed, mul_assoc, inv_mul_eq_iff_eq_mul]
  apply Subtype.ext
  rw [coe_mul, coe_mul, diag2_coe', hi, geometricEigenvalue_eq]
  have hu := eval_omega_ne_zero τ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [g, eigenbasis, embed_val, matrix_apply, Matrix.mul_apply, Fin.sum_univ_two,
      ← eval_omega_sq τ] <;> field_simp <;> ring

end Langlands.Endoscopy.EllipticSL2
