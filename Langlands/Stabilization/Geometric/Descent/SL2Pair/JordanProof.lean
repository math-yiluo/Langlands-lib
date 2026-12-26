import Langlands.Stabilization.Geometric.Descent.SL2Pair.Jordan
import Langlands.GroupScheme.Reductive.DirectProductProof
import Langlands.GroupScheme.SpecialLinearSimplyConnected
import Langlands.GroupScheme.Rational.VectorGroupUnipotent
import Langlands.GroupScheme.Rational.SplitTorusFactorization

/-! # The quarter turn and the transvection in `SL₂ × SL₂`: proof of the Jordan properties -/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open scoped MatrixGroups CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.SpecialLinear.BinaryRoot

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

section Matrices

variable (R : Type u) [CommRing R]

/-- The quarter turn has order dividing four. -/
theorem rotation_pow_four : rotation R ^ 4 = 1 := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_pow]
  fin_cases i <;> fin_cases j <;>
    simp [rotation, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

/-- The quarter turn and the transvection do not commute over a nonzero ring. -/
theorem rotation_mul_shear_ne [Nontrivial R] : rotation R * shear R ≠ shear R * rotation R := by
  intro h
  have h00 : ((rotation R * shear R : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) 0 0 =
      ((shear R * rotation R : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) 0 0 := by
    rw [h]
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00
  simp [rotation, shear, Matrix.SpecialLinearGroup.transvection_coe] at h00

/-- The transvection is nontrivial over a nonzero ring. -/
theorem shear_ne_one [Nontrivial R] : shear R ≠ 1 := by
  intro h
  have h01 := congrArg (fun x : SL(2, R) => (x : Matrix (Fin 2) (Fin 2) R) 0 1) h
  simp [shear, Matrix.SpecialLinearGroup.transvection_coe] at h01

end Matrices

section Sections

variable (R : Type u) [CommRing R]

theorem coordinates_c : coordinates R (c R) = (rotation R, 1) :=
  (coordinates R).apply_symm_apply _

theorem coordinates_u : coordinates R (u R) = (1, shear R) :=
  (coordinates R).apply_symm_apply _

theorem coordinates_gamma : coordinates R (gamma R) = (rotation R, shear R) :=
  (coordinates R).apply_symm_apply _

/-- `γ = c u`. -/
theorem c_mul_u : c R * u R = gamma R := by
  apply (coordinates R).injective
  rw [map_mul, coordinates_c, coordinates_u, coordinates_gamma, Prod.mk_mul_mk, mul_one, one_mul]

/-- The two factors of `γ` commute. -/
theorem commute_c_u : Commute (c R) (u R) := by
  show c R * u R = u R * c R
  apply (coordinates R).injective
  rw [map_mul, map_mul, coordinates_c, coordinates_u, Prod.mk_mul_mk, Prod.mk_mul_mk,
    mul_one, one_mul, mul_one, one_mul]

/-- `c⁴ = 1`. -/
theorem c_pow_four : c R ^ 4 = 1 := by
  apply (coordinates R).injective
  rw [map_pow, coordinates_c, map_one]
  exact Prod.ext (rotation_pow_four R) (one_pow 4)

/-- `c` is not central: it does not commute with the transvection in the first factor. -/
theorem c_not_mem_center [Nontrivial R] :
    c R ∉ Subgroup.center (rationalPoints (group R)) := by
  intro h
  have hc := Subgroup.mem_center_iff.mp h ((coordinates R).symm (shear R, 1))
  have h1 := congrArg (fun x => (coordinates R x).1) hc
  simp only [map_mul, MulEquiv.apply_symm_apply, coordinates_c, Prod.fst_mul] at h1
  exact rotation_mul_shear_ne R h1.symm

/-- `u ≠ 1`. -/
theorem u_ne_one [Nontrivial R] : u R ≠ 1 := by
  intro h
  have h2 := congrArg (fun x => (coordinates R x).2) h
  simp only [coordinates_u, map_one, Prod.snd_one] at h2
  exact shear_ne_one R h2

/-- The upper additive root group of the second factor. -/
abbrev secondRoot : VectorGroup.groupScheme (CommRingCat.of R) 1 ⟶ group R :=
  upperMap (CommRingCat.of R) ≫ prodInr (factor R) (factor R)

/-- `u` is the image of a section of the additive root group of the second factor. -/
theorem exists_secondRoot_eq_u :
    ∃ x : rationalPoints (VectorGroup.groupScheme (CommRingCat.of R) 1),
      rationalPoints.map (secondRoot R) x = u R := by
  obtain ⟨x, hx⟩ := exists_rational_rootPoint R (show (0 : Fin 2) ≠ 1 by decide) 1
  refine ⟨x, ?_⟩
  apply (coordinates R).injective
  rw [coordinates_u]
  have hmap : rationalPoints.map (secondRoot R) x =
      (productPointsEquiv (factor R) (factor R) _).symm
        (1, rationalPoints.map (upperMap (CommRingCat.of R)) x) := by
    rw [rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc, prodInr,
      comp_homOfPoints]
    rfl
  rw [hmap]
  simp only [coordinates, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  exact Prod.ext (rationalMatrixEquiv R).map_one hx

end Sections

section Field

variable (k : Type u) [Field k]

/-- The one-dimensional vector group is affine over the field. -/
private theorem vectorGroup_isAffineHom :
    IsAffineHom (VectorGroup.groupScheme (CommRingCat.of k) 1).X.hom := by
  change IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k))))
  infer_instance

/-- The one-dimensional vector group is locally of finite type over the field. -/
private theorem vectorGroup_locallyOfFiniteType :
    LocallyOfFiniteType (VectorGroup.groupScheme (CommRingCat.of k) 1).X.hom := by
  change LocallyOfFiniteType
    (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k))))
  apply HasRingHomProperty.Spec_iff.mpr
  exact RingHom.finiteType_algebraMap.mpr inferInstance

/-- `SL₂ × SL₂` is semisimple. -/
theorem isSemisimple_group : IsSemisimple (group k) :=
  DirectProduct.isSemisimple_tensor (SpecialLinear.isSimplyConnected (Fin 2) k).isSemisimple
    (SpecialLinear.isSimplyConnected (Fin 2) k).isSemisimple

/-- In characteristic zero `c` acts semisimply in every matrix representation indexed by
`Fin n`, since `X⁴ - 1` is a separable annihilator of its matrix. -/
theorem c_isSemisimple [CharZero k] : SemisimplePoint.IsSemisimple (c k) := by
  intro n ρ
  have hA : (ρ.rationalMatrix (c k) : Matrix (Fin n) (Fin n) k) ^ 4 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, c_pow_four, map_one, Units.val_one]
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (n := 4) (1 : k) (by norm_num) one_ne_zero).squarefree
  rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, ← Matrix.toLin'_pow, hA,
    Matrix.toLin'_one, map_one]
  exact sub_self _

/-- Over a perfect field `u` acts unipotently in every matrix representation. -/
theorem rationalMatrix_u_isNilpotent [PerfectField k] (n : Type) [Fintype n] [DecidableEq n]
    (ρ : MatrixRepresentation (group k) n) :
    IsNilpotent ((ρ.rationalMatrix (u k) : Matrix n n k) - 1) := by
  obtain ⟨x, hx⟩ := exists_secondRoot_eq_u k
  have := vectorGroup_isAffineHom k
  have := vectorGroup_locallyOfFiniteType k
  rw [← hx, rationalPoints.map_apply, ← MatrixRepresentation.rationalMatrix_restrict]
  exact (perfectFieldUnipotentRationalPoints k _).1 (VectorGroup.isUnipotent k 1) n
    (ρ.restrict (secondRoot k)) x

/-- In characteristic zero, `γ = c u` is not semisimple. -/
theorem gamma_not_isSemisimple [CharZero k] : ¬ SemisimplePoint.IsSemisimple (gamma k) := by
  intro hγ
  obtain ⟨x, hx⟩ := exists_secondRoot_eq_u k
  have hss := isSemisimple_group k
  have := hss.isConnectedReductive.isAffineHom
  have := hss.isConnectedReductive.smooth
  have := vectorGroup_isAffineHom k
  have := vectorGroup_locallyOfFiniteType k
  apply u_ne_one k
  rw [← hx]
  apply SemisimplePoint.eq_one_of_commute_of_mul (secondRoot k) (VectorGroup.isUnipotent k 1) x
    (c_isSemisimple k)
  · rw [hx]
    exact commute_c_u k
  · rw [hx, c_mul_u]
    exact hγ

end Field

/-- **The Jordan properties of `γ = (t, v)` in `SL₂ × SL₂`.** -/
theorem jordan : JordanStatement.{u} := by
  intro k _ _
  exact ⟨isSemisimple_group k, c_mul_u k, commute_c_u k, c_pow_four k, c_not_mem_center k,
    c_isSemisimple k, u_ne_one k, rationalMatrix_u_isNilpotent k, gamma_not_isSemisimple k⟩

end Langlands.Stabilization.Geometric.Descent.SL2Pair
