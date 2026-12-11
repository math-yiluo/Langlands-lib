import Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.CyclicEtale
import Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.RingSupports
import Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.RegularCommutant
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Mathlib.RingTheory.Norm.Transitivity

/-! # A basis of the upper matrix algebra fixed by the generator

For an unramified similitude datum over `F` with cyclic étale algebra `L`, the upper matrix
algebra `R_L` is the scalar extension of the base matrix algebra `R_F` along `F → L`
(`isBaseChange_matrixExtend`). The extension of an `F`-basis of `R_F` is therefore an
`L`-basis of `R_L` whose vectors are fixed by the generator `θ` acting entrywise. In this
basis `θ` acts on coordinates through the generator `σ` of `L/F`. Consequences:

- the `L`-determinant of an extension of an `F`-linear map `f` of `R_F` is the image of the
  determinant of `f`;
- the `F`-determinant of an `L`-linear map is the norm of its `L`-determinant;
- the `F`-determinant of `1 - g ∘ θ⁻¹`, for `g` an `L`-linear map, is computed by the
  determinant of `1` minus the product of the matrices of `g` twisted by the powers of `σ⁻¹`
  (`IsCyclicAlgebra.det_semilinearDefect`). -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

namespace UnramifiedSimilitudeDatum

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n)

/-! ### Scalar structures -/

/-- The `F`-module structure of the upper matrix algebra, through the cyclic algebra `L`. -/
abbrev upperMatrixModule : Module F D.upper.unitary.R :=
  Module.compHom D.upper.unitary.R (algebraMap F D.extension.L)

attribute [local instance] upperMatrixModule

theorem upperMatrix_smul_def (c : F) (X : D.upper.unitary.R) :
    c • X = algebraMap F D.extension.L c • X := rfl

theorem upperMatrix_isScalarTower : IsScalarTower F D.extension.L D.upper.unitary.R :=
  ⟨fun c s X => by
    rw [Algebra.smul_def c s, mul_smul]
    rfl⟩

attribute [local instance] upperMatrix_isScalarTower

/-- The base matrix algebra is finite-dimensional over `F`. -/
theorem finiteDimensional_baseMatrix : FiniteDimensional F D.base.unitary.R :=
  D.base.finiteDimensional_matrixAlgebra D.quadratic

attribute [local instance] finiteDimensional_baseMatrix

section Coefficients

local instance baseCoefficientAlgebra : Algebra F D.base.M := D.base.scalar.toAlgebra

local instance upperExtensionCoefficientAlgebra : Algebra D.extension.L D.upper.M :=
  D.upper.scalar.toAlgebra

local instance upperCoefficientModule : Module F D.upper.M :=
  Module.compHom D.upper.M (algebraMap F D.extension.L)

local instance upperCoefficientScalarTower : IsScalarTower F D.extension.L D.upper.M :=
  ⟨fun c s m => by
    rw [Algebra.smul_def c s, mul_smul]
    rfl⟩

/-- Extension of coefficients as an `F`-linear map. -/
def coefficientExtendLinear : D.base.M →ₗ[F] D.upper.M where
  toFun := D.coefficientExtend
  map_add' := map_add _
  map_smul' c m := by
    change D.coefficientExtend (D.base.scalar c * m) =
      D.upper.scalar (algebraMap F D.extension.L c) * D.coefficientExtend m
    rw [map_mul, D.coefficientExtend_scalar]

/-- The tensor coordinates as an `L`-linear equivalence. -/
def tensorLinearEquiv : D.extension.L ⊗[F] D.base.M ≃ₗ[D.extension.L] D.upper.M where
  toFun := D.tensorCoordinates
  invFun := D.tensorCoordinates.symm
  left_inv := D.tensorCoordinates.left_inv
  right_inv := D.tensorCoordinates.right_inv
  map_add' := map_add _
  map_smul' s x := by
    induction x using TensorProduct.inductionOn with
    | tmul t m =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, RingHom.id_apply]
      change D.tensorCoordinates ((s * t) ⊗ₜ[F] m) =
        D.upper.scalar s * D.tensorCoordinates (t ⊗ₜ[F] m)
      rw [D.tensorCoordinates_tmul, D.tensorCoordinates_tmul, map_mul, mul_assoc]
    | add x y hx hy =>
      rw [smul_add, map_add, map_add, hx, hy, smul_add]

theorem isBaseChange_coefficientExtend :
    IsBaseChange D.extension.L D.coefficientExtendLinear :=
  IsBaseChange.of_equiv D.tensorLinearEquiv fun m => by
    change D.tensorCoordinates (1 ⊗ₜ[F] m) = D.coefficientExtend m
    rw [D.tensorCoordinates_tmul, map_one, one_mul]

/-- Matrix coordinates of the base matrix algebra as an `F`-linear equivalence. -/
def baseMatrixLinearEquiv : (Fin n → Fin n → D.base.M) ≃ₗ[F] D.base.unitary.R where
  toFun A w i j := A i j w
  invFun X i j w := X w i j
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c A := by
    funext w i j
    exact (D.base.ring_smul_entry c
      (show D.base.unitary.R from fun w i j => A i j w) w i j).symm

/-- Matrix coordinates of the upper matrix algebra as an `L`-linear equivalence. -/
def upperMatrixLinearEquiv :
    (Fin n → Fin n → D.upper.M) ≃ₗ[D.extension.L] D.upper.unitary.R where
  toFun A w i j := A i j w
  invFun X i j w := X w i j
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' s A := by
    funext w i j
    exact (D.upper.ring_smul_entry s
      (show D.upper.unitary.R from fun w i j => A i j w) w i j).symm

/-- Extension of coefficients of matrices as an `F`-linear map. -/
def matrixExtendLinear : D.base.unitary.R →ₗ[F] D.upper.unitary.R :=
  (D.upperMatrixLinearEquiv.restrictScalars F).toLinearMap ∘ₗ
    (D.coefficientExtendLinear.compLeft (Fin n)).compLeft (Fin n) ∘ₗ
      D.baseMatrixLinearEquiv.symm.toLinearMap

theorem matrixExtendLinear_apply (X : D.base.unitary.R) :
    D.matrixExtendLinear X = D.matrixExtend X := rfl

theorem isBaseChange_matrixExtend : IsBaseChange D.extension.L D.matrixExtendLinear := by
  have h := IsBaseChange.finitePow (Fin n)
    (IsBaseChange.finitePow (Fin n) D.isBaseChange_coefficientExtend)
  refine (IsBaseChange.iff_of_equiv_comm D.baseMatrixLinearEquiv D.upperMatrixLinearEquiv
    (LinearMap.ext fun A => ?_)).mp h
  rfl

end Coefficients

/-! ### The basis -/

/-- The scalar extension of an `F`-basis of the base matrix algebra. -/
def upperBasis : Module.Basis (Fin (Module.finrank F D.base.unitary.R)) D.extension.L
    D.upper.unitary.R :=
  D.isBaseChange_matrixExtend.basis (Module.finBasis F D.base.unitary.R)

theorem upperBasis_apply (i : Fin (Module.finrank F D.base.unitary.R)) :
    D.upperBasis i = D.matrixExtend (Module.finBasis F D.base.unitary.R i) :=
  IsBaseChange.basis_apply _ _ i

theorem upperBasis_repr_matrixExtend (X : D.base.unitary.R)
    (i : Fin (Module.finrank F D.base.unitary.R)) :
    D.upperBasis.repr (D.matrixExtend X) i =
      algebraMap F D.extension.L ((Module.finBasis F D.base.unitary.R).repr X i) :=
  IsBaseChange.basis_repr_comp_apply _ _ X i

theorem free_upperMatrix : Module.Free D.extension.L D.upper.unitary.R :=
  Module.Free.of_basis D.upperBasis

theorem finite_upperMatrix : Module.Finite D.extension.L D.upper.unitary.R :=
  Module.Finite.of_basis D.upperBasis

attribute [local instance] free_upperMatrix finite_upperMatrix

theorem finiteDimensional_upperMatrix : FiniteDimensional F D.upper.unitary.R := by
  have : Module.Finite F D.extension.L := D.cyclic.1
  exact Module.Finite.trans D.extension.L D.upper.unitary.R

/-! ### The generator on matrices -/

theorem matrixAction_apply (X : D.upper.unitary.R) (k : D.upper.unitary.W) (i j : Fin n) :
    D.matrixAction X k i j = D.coefficientAction (fun w => X w i j) k := rfl

theorem matrixAction_matrixExtend (X : D.base.unitary.R) :
    D.matrixAction (D.matrixExtend X) = D.matrixExtend X := by
  funext k i j
  rw [matrixAction_apply]
  change D.coefficientAction (D.coefficientExtend fun w => X w i j) k = _
  rw [D.coefficientAction_extend]
  rfl

theorem matrixAction_smul (s : D.extension.L) (X : D.upper.unitary.R) :
    D.matrixAction (s • X) = D.generator s • D.matrixAction X := by
  funext k i j
  rw [matrixAction_apply, D.upper.ring_smul_entry, matrixAction_apply]
  have h : (fun w => (s • X) w i j) = D.upper.scalar s * fun w => X w i j :=
    funext fun w => D.upper.ring_smul_entry s X w i j
  rw [h, map_mul, D.coefficientAction_scalar]
  rfl

theorem matrixAction_symm_smul (s : D.extension.L) (X : D.upper.unitary.R) :
    D.matrixAction.symm (s • X) = D.generator.symm s • D.matrixAction.symm X := by
  apply D.matrixAction.injective
  rw [RingEquiv.apply_symm_apply, matrixAction_smul, AlgEquiv.apply_symm_apply,
    RingEquiv.apply_symm_apply]

/-- The inverse of the generator on matrices, as an `F`-linear map. -/
def matrixActionSymmLinear : D.upper.unitary.R →ₗ[F] D.upper.unitary.R where
  toFun := D.matrixAction.symm
  map_add' := map_add _
  map_smul' c X := by
    rw [RingHom.id_apply, upperMatrix_smul_def, upperMatrix_smul_def, matrixAction_symm_smul,
      AlgEquiv.commutes]

theorem matrixActionSymmLinear_apply (X : D.upper.unitary.R) :
    D.matrixActionSymmLinear X = D.matrixAction.symm X := rfl

theorem upperBasis_equivFun_matrixAction (X : D.upper.unitary.R) :
    D.upperBasis.equivFun (D.matrixAction X) = fun i => D.generator (D.upperBasis.equivFun X i) := by
  have h : D.matrixAction X =
      D.upperBasis.equivFun.symm fun i => D.generator (D.upperBasis.equivFun X i) := by
    conv_lhs => rw [← D.upperBasis.sum_equivFun X]
    rw [map_sum, Module.Basis.equivFun_symm_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [matrixAction_smul, upperBasis_apply, matrixAction_matrixExtend]
  rw [h, LinearEquiv.apply_symm_apply]

theorem upperBasis_equivFun_matrixAction_symm (X : D.upper.unitary.R) :
    D.upperBasis.equivFun (D.matrixAction.symm X) =
      fun i => D.generator.symm (D.upperBasis.equivFun X i) := by
  funext i
  have h := congrFun (D.upperBasis_equivFun_matrixAction (D.matrixAction.symm X)) i
  rw [RingEquiv.apply_symm_apply] at h
  rw [h, AlgEquiv.symm_apply_apply]

/-- In the generator-fixed basis, conjugating an `L`-linear map by the inverse of the
generator applies the inverse of `σ` to its matrix. -/
theorem toMatrix_matrixAction_conj (g g' : D.upper.unitary.R →ₗ[D.extension.L] D.upper.unitary.R)
    (hg' : ∀ X, g' X = D.matrixAction.symm (g (D.matrixAction X))) :
    LinearMap.toMatrix D.upperBasis D.upperBasis g' =
      (LinearMap.toMatrix D.upperBasis D.upperBasis g).map D.generator.symm := by
  refine Matrix.ext fun i j => ?_
  rw [LinearMap.toMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply, hg',
    upperBasis_apply, matrixAction_matrixExtend, ← upperBasis_apply,
    ← Module.Basis.equivFun_apply, ← Module.Basis.equivFun_apply,
    upperBasis_equivFun_matrixAction_symm]

/-! ### Determinants -/

/-- The `L`-determinant of an extension of an `F`-linear map of the base matrix algebra. -/
theorem det_eq_algebraMap_det (f : D.base.unitary.R →ₗ[F] D.base.unitary.R)
    (g : D.upper.unitary.R →ₗ[D.extension.L] D.upper.unitary.R)
    (h : ∀ X, g (D.matrixExtend X) = D.matrixExtend (f X)) :
    LinearMap.det g = algebraMap F D.extension.L (LinearMap.det f) := by
  have hM : LinearMap.toMatrix D.upperBasis D.upperBasis g =
      (LinearMap.toMatrix (Module.finBasis F D.base.unitary.R)
        (Module.finBasis F D.base.unitary.R) f).map (algebraMap F D.extension.L) := by
    refine Matrix.ext fun i j => ?_
    rw [LinearMap.toMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply, upperBasis_apply,
      h, upperBasis_repr_matrixExtend]
  rw [← LinearMap.det_toMatrix D.upperBasis,
    ← LinearMap.det_toMatrix (Module.finBasis F D.base.unitary.R), hM, RingHom.map_det]
  rfl

/-- The `F`-determinant of an `L`-linear map of the upper matrix algebra is the norm of its
`L`-determinant. -/
theorem det_restrictScalars (g : D.upper.unitary.R →ₗ[D.extension.L] D.upper.unitary.R) :
    LinearMap.det (g.restrictScalars F) = Algebra.norm F (LinearMap.det g) :=
  LinearMap.det_restrictScalars

/-- The norm of an element of `F` is its power by the degree. -/
theorem norm_algebraMap (x : F) :
    Algebra.norm F (algebraMap F D.extension.L x) = x ^ D.degree := by
  rw [Algebra.norm_algebraMap, D.cyclic.2.1]

/-- The inverse generator also makes `L` a cyclic algebra. -/
theorem isCyclicAlgebra_generator_symm : IsCyclicAlgebra D.generator⁻¹ D.degree := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := D.cyclic
  refine ⟨h1, h2, h3, by rw [orderOf_inv]; exact h4, fun x hx => h5 x ?_⟩
  have := congrArg D.generator hx
  rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] at this
  exact this.symm

/-- **The twisted determinant.** For an `L`-linear map `g`, the image in `L` of the
`F`-determinant of `1 - g ∘ θ⁻¹` is the determinant of `1` minus the ordered product of the
matrices of `g` twisted by the powers of `σ⁻¹`. -/
theorem algebraMap_det_id_sub_comp_matrixActionSymm
    (g : D.upper.unitary.R →ₗ[D.extension.L] D.upper.unitary.R) :
    algebraMap F D.extension.L
        (LinearMap.det (LinearMap.id - g.restrictScalars F ∘ₗ D.matrixActionSymmLinear)) =
      Matrix.det (1 - ((List.range D.degree).map fun i =>
        (LinearMap.toMatrix D.upperBasis D.upperBasis g).map
          ((D.generator⁻¹ ^ i : D.extension.L ≃ₐ[F] D.extension.L))).prod) := by
  classical
  let A := LinearMap.toMatrix D.upperBasis D.upperBasis g
  let e : D.upper.unitary.R ≃ₗ[F] (Fin (Module.finrank F D.base.unitary.R) → D.extension.L) :=
    D.upperBasis.equivFun.restrictScalars F
  have hconj : e.toLinearMap ∘ₗ
      (LinearMap.id - g.restrictScalars F ∘ₗ D.matrixActionSymmLinear) ∘ₗ e.symm.toLinearMap =
      1 - (Matrix.toLinAlgEquiv' A).restrictScalars F *
        coordinateAut D.generator⁻¹ (Fin (Module.finrank F D.base.unitary.R)) := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, Module.End.one_apply,
      Module.End.mul_apply, LinearMap.restrictScalars_apply, matrixActionSymmLinear_apply]
    congr 1
    change D.upperBasis.equivFun (g (D.matrixAction.symm (D.upperBasis.equivFun.symm v))) = _
    rw [Module.Basis.equivFun_apply,
      ← LinearMap.toMatrix_mulVec_repr D.upperBasis D.upperBasis g,
      ← Module.Basis.equivFun_apply, upperBasis_equivFun_matrixAction_symm,
      LinearEquiv.apply_symm_apply, Matrix.toLinAlgEquiv'_apply]
    rfl
  rw [← LinearMap.det_conj _ e, hconj]
  exact D.isCyclicAlgebra_generator_symm.det_semilinearDefect A

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
