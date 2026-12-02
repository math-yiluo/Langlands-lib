import Langlands.GroupScheme.FiniteAlgebraUnits
import Langlands.GroupScheme.GeneralLinear
import Langlands.GroupScheme.CorepresentedAffineComparison
import Langlands.GroupScheme.Torus.Split
import Mathlib.RingTheory.MatrixAlgebra

/-! # The matrix chart of an already split algebra on its unit group scheme -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj TensorProduct

universe u

namespace Langlands.GroupScheme.FiniteAlgebraUnits

variable {F A : Type u} [Field F] [Ring A] [Algebra F A] {n d : ℕ}
  (e : A ≃ₐ[F] Matrix (Fin n) (Fin n) F)

/-- A matrix chart over `F` on the algebra extends to any commutative `F`-algebra. -/
def matrixChartBaseChange (R : Type u) [CommRing R] [Algebra F R] :
    R ⊗[F] A ≃ₐ[R] Matrix (Fin n) (Fin n) R where
  __ := ((Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[F] R) e).trans
    (matrixEquivTensor (Fin n) F R).symm).toRingEquiv
  commutes' r := by
    change (matrixEquivTensor (Fin n) F R).symm (r ⊗ₜ[F] e 1) = _
    rw [map_one, matrixEquivTensor_apply_symm, Matrix.map_one _ (map_zero _) (map_one _),
      Algebra.algebraMap_eq_smul_one]

@[simp]
theorem matrixChartBaseChange_tmul {R : Type u} [CommRing R] [Algebra F R] (r : R) (a : A) :
    matrixChartBaseChange e R (r ⊗ₜ[F] a) = r • (e a).map (algebraMap F R) := rfl

/-- The extension is natural in the coefficient algebra. -/
theorem matrixChartBaseChange_naturality {R S : Type u} [CommRing R] [CommRing S]
    [Algebra F R] [Algebra F S] (f : R →ₐ[F] S) (x : R ⊗[F] A) :
    matrixChartBaseChange e S (Algebra.TensorProduct.map f (AlgHom.id F A) x) =
      (matrixChartBaseChange e R x).map f := by
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, matrixChartBaseChange_tmul]
    ext i j
    simp [Matrix.map_apply, Matrix.smul_apply]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, Matrix.map_add _ (map_add f)]

variable (b : Module.Basis (Fin d) F A)

local notation "R₀" => CommRingCat.of F
local notation "GLₙ" => GeneralLinear.groupScheme (Fin n) R₀

private def matrixModel (T : Over (Spec R₀)) :
    (T ⟶ (groupScheme b).X) ≃* Matrix.GeneralLinearGroup (Fin n) Γ(T.left, ⊤) :=
  (pointsEquiv b T).trans (Units.mapEquiv
    (matrixChartBaseChange e ((algΓ R₀).obj T).unop).toRingEquiv.toMulEquiv)

private theorem matrixModel_naturality {T T' : Over (Spec R₀)}
    (f : T' ⟶ T) (x : T ⟶ (groupScheme b).X) :
    matrixModel e b T' (f ≫ x) = Matrix.GeneralLinearGroup.map f.left.appTop.hom
      (matrixModel e b T x) := by
  change Units.mapEquiv _ (pointsEquiv b T' (f ≫ x)) = _
  rw [pointsEquiv_naturality]
  apply Units.ext
  exact matrixChartBaseChange_naturality e (((algΓ R₀).map f).unop.hom) (pointsEquiv b T x).val

/-- The isomorphism of unit group schemes attached to a matrix chart over the base field. -/
def matrixChartIso : groupScheme b ≅ GLₙ :=
  isoOfPointModels (fun T => Matrix.GeneralLinearGroup (Fin n) Γ(T.left, ⊤))
    (fun f => Matrix.GeneralLinearGroup.map f.left.appTop.hom)
    (matrixModel e b) (GeneralLinear.pointsEquiv (Fin n) R₀)
    (matrixModel_naturality e b) (fun {_ _} f x => GeneralLinear.pointsEquiv_naturality f x)

private theorem matrixChartIso_points (T : Over (Spec R₀)) (x : T ⟶ (groupScheme b).X) :
    GeneralLinear.pointsEquiv (Fin n) R₀ T (x ≫ (matrixChartIso e b).hom.hom.hom) =
      matrixModel e b T x :=
  isoOfPointModels_hom _ _ _ _ (matrixModel_naturality e b)
    (fun {_ _} f y => GeneralLinear.pointsEquiv_naturality f y) T x

/-- On affine points the group-scheme isomorphism takes units via the extended matrix chart. -/
theorem matrixChartIso_affinePoints (S : CommAlgCat.{u} R₀) (x : (groupScheme b).affinePoints S) :
    GeneralLinear.affinePointsEquiv (Fin n) R₀ S
      ((groupScheme b).affinePointsTarget (matrixChartIso e b).hom S x) =
      Units.mapEquiv (matrixChartBaseChange e S).toRingEquiv.toMulEquiv
        (affinePointsEquiv b S x) := by
  let T := (algSpec R₀).obj (op S)
  let f := (Corepresented.affineSectionsIso S).hom.hom
  have hG := Corepresented.map_affineSectionsIso_pointsEquiv
    (functor F A) (corepresentableBy b) S x
  change Units.map (Algebra.TensorProduct.map f (AlgHom.id F A)).toMonoidHom
    (pointsEquiv b T x) = affinePointsEquiv b S x at hG
  have hH := Corepresented.map_affineSectionsIso_pointsEquiv
    (GeneralLinear.functor (Fin n) R₀) (GeneralLinear.corepresentableBy (Fin n) R₀) S
    (x ≫ (matrixChartIso e b).hom.hom.hom)
  change Matrix.GeneralLinearGroup.map f.toRingHom
    (GeneralLinear.pointsEquiv (Fin n) R₀ T (x ≫ (matrixChartIso e b).hom.hom.hom)) =
      GeneralLinear.affinePointsEquiv (Fin n) R₀ S
        ((groupScheme b).affinePointsTarget (matrixChartIso e b).hom S x) at hH
  rw [← hH, matrixChartIso_points]
  apply Units.ext
  change (matrixChartBaseChange e _ (pointsEquiv b T x).val).map f =
    matrixChartBaseChange e S (affinePointsEquiv b S x).val
  rw [← matrixChartBaseChange_naturality]
  exact congrArg (fun z : (S ⊗[F] A)ˣ => matrixChartBaseChange e S z.val) hG

end Langlands.GroupScheme.FiniteAlgebraUnits
