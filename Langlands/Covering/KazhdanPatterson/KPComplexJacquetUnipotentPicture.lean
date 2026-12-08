import Langlands.Covering.KazhdanPatterson.KPComplexJacquetUnipotentPolynomials
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetFunctionalEquationStatement
import Langlands.Representation.Archimedean.PrincipalSeriesStability
import Langlands.Group.GL.UpperUnipotentUnitPowers

/-!
# Principal-series functions on the open cell in unipotent coordinates

For a function `G` on `GL_r(ℂ)`, its values `G(w₀⁻¹ n(x))` on the open cell in the coordinates
`x` of the upper unipotent group, and the expression of the right derivative `R(X) G` there
by a multiplication and a derivative along a polynomial vector field. See the paired Markdown.
-/

noncomputable section

open scoped ComplexConjugate Manifold ContDiff Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.SeminormBound

open Langlands.Archimedean Langlands.GeneralLinear
open Langlands.KazhdanPatterson.WeightedPolynomial

variable {r : ℕ}

local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "G" => Langlands.GeneralLinear r ℂ

/-! ### Coordinates of the unipotent group -/

/-- The upper unipotent group element with coordinates `x`. -/
def unip (x : Coord r → ℂ) : G :=
  ((inversionCoordinates (F := ℂ) (Fin.revPerm : Equiv.Perm (Fin r))).symm x).val

theorem unip_val (x : Coord r → ℂ) : ((unip x : G) : M) = unipMat x := rfl

/-- The strictly upper triangular matrix with entries `v`. -/
def matOf (v : Coord r → ℂ) : M :=
  fun i j => if h : i < j then v (coordAt i j h) else 0

/-- The entries of a matrix at the strictly upper positions. -/
def coordsOf (A : M) : Coord r → ℂ := fun p => A p.1.1 p.1.2

theorem matOf_coordsOf {A : M} (hA : ∀ i j : Fin r, ¬ i < j → A i j = 0) :
    matOf (coordsOf A) = A := by
  ext i j
  by_cases h : i < j
  · simp [matOf, coordsOf, h, coordAt]
  · simp [matOf, h, hA i j h]

theorem unipMat_eq (x : Coord r → ℂ) : unipMat x = 1 + matOf x := by
  ext i j
  rw [unipMat_apply, Matrix.add_apply, matOf]
  by_cases h : i < j
  · simp [h, Matrix.one_apply_ne h.ne]
  · by_cases h' : i = j
    · subst h'; simp
    · simp [h, h', Matrix.one_apply_ne h']

/-- `matOf` as a continuous real-linear map. -/
def matOfCLM : (Coord r → ℂ) →L[ℝ] M :=
  LinearMap.toContinuousLinearMap
    { toFun := matOf
      map_add' := fun v w => by
        ext i j
        by_cases h : i < j <;> simp [matOf, h]
      map_smul' := fun c v => by
        ext i j
        by_cases h : i < j <;> simp [matOf, h] }

theorem matOfCLM_apply (v : Coord r → ℂ) : matOfCLM v = matOf v := rfl

theorem hasFDerivAt_unipMat (x : Coord r → ℂ) :
    HasFDerivAt (fun y : Coord r → ℂ => unipMat y) (matOfCLM (r := r)) x := by
  have h : (fun y : Coord r → ℂ => unipMat y) = fun y => 1 + matOfCLM y := by
    funext y; rw [unipMat_eq, matOfCLM_apply]
  rw [h]
  exact (matOfCLM.hasFDerivAt).const_add (1 : M)

/-! ### The long Weyl element and the open-cell picture -/

/-- The long Weyl element `w₀⁻¹ = w₀` of the Kazhdan–Patterson integrand. -/
theorem permutation_revPerm_inv :
    (GeneralLinear.permutation r ℂ Fin.revPerm)⁻¹ = weylLong r ℂ := by
  rw [← weylLong_inv]
  rfl

/-- The open-cell picture `x ↦ G(w₀⁻¹ n(x))` of a function `G` on `GL_r(ℂ)`. -/
def nPic (f : G → ℂ) (x : Coord r → ℂ) : ℂ := f (weylLong r ℂ * unip x)

theorem nPic_eq_unitsExtension (f : G → ℂ) (x : Coord r → ℂ) :
    nPic f x = unitsExtension f (((weylLong r ℂ : G) : M) * unipMat x) := by
  rw [nPic, ← unip_val, ← Units.val_mul]
  exact (unitsExtension_val f _).symm

theorem kpComplexCoordinateJacquetIntegrand_eq_nPic (f : G → ℂ) (x : Coord r → ℂ) :
    kpComplexCoordinateJacquetIntegrand f x =
      conj ((Langlands.LocalFactor.Archimedean.complexStandardCharacter
        (∑ p : Coord r, if (p.1.2 : ℕ) = p.1.1 + 1 then x p else 0) : Circle) : ℂ) * nPic f x := by
  rw [kpComplexCoordinateJacquetIntegrand, nPic, permutation_revPerm_inv]
  rfl

theorem hasFDerivAt_nPic {f : G → ℂ} (hf : ContMDiff (matrixModel ℂ r) 𝓘(ℝ, ℂ) ∞ f)
    (x : Coord r → ℂ) :
    HasFDerivAt (nPic f)
      ((fderiv ℝ (unitsExtension f) (((weylLong r ℂ : G) : M) * unipMat x)).comp
        (((weylLong r ℂ : G) : M) • matOfCLM)) x := by
  have hg : IsUnit (((weylLong r ℂ : G) : M) * unipMat x) := by
    rw [← unip_val, ← Units.val_mul]; exact Units.isUnit _
  have h1 := (differentiableAt_unitsExtension hf hg).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Coord r → ℂ => ((weylLong r ℂ : G) : M) * unipMat y)
      (((weylLong r ℂ : G) : M) • matOfCLM) x :=
    (hasFDerivAt_unipMat x).const_mul (((weylLong r ℂ : G) : M))
  have h3 := h1.comp x h2
  have hfun : nPic f = (unitsExtension f) ∘ fun y : Coord r → ℂ =>
      ((weylLong r ℂ : G) : M) * unipMat y := by
    funext y; rw [Function.comp_apply, nPic_eq_unitsExtension]
  rw [hfun]
  exact h3

theorem differentiable_nPic {f : G → ℂ} (hf : ContMDiff (matrixModel ℂ r) 𝓘(ℝ, ℂ) ∞ f) :
    Differentiable ℝ (nPic f) := fun x => (hasFDerivAt_nPic hf x).differentiableAt

theorem fderiv_nPic_apply {f : G → ℂ} (hf : ContMDiff (matrixModel ℂ r) 𝓘(ℝ, ℂ) ∞ f)
    (x v : Coord r → ℂ) :
    fderiv ℝ (nPic f) x v =
      fderiv ℝ (unitsExtension f) (((weylLong r ℂ : G) : M) * unipMat x)
        (((weylLong r ℂ : G) : M) * matOf v) := by
  rw [(hasFDerivAt_nPic hf x).fderiv]
  rfl

end Langlands.KazhdanPatterson.SeminormBound
