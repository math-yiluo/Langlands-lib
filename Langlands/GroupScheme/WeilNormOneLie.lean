import Langlands.GroupScheme.WeilNormOneLieStatement
import Langlands.GroupScheme.LieNormOne
import Langlands.GroupScheme.Lie.BracketBaseChange
import Langlands.Geometry.Building.TameDescent.WeilRestrictionRoots

/-! # Lie coordinates compatible with the tensor formula for Weil restriction -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Opposite
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.GroupScheme
open scoped Lie.FieldLie
open CentralSimpleUnits CentralSimple
namespace WeilNormOneLie
open Langlands.GroupScheme.Lie Geometry.Building GaloisPointComparison Langlands.AlgebraicGeometry.Picard.DualNumberBaseChange

set_option maxRecDepth 4000
set_option maxHeartbeats 900000

section Evaluation
variable (k E : Type u) [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
  (H : GroupScheme (Spec (CommRingCat.of E))) [IsAffineHom H.X.hom]
  [LocallyOfFiniteType H.X.hom]

local notation "W" => weilRestriction k E H
local notation "ev" => weilEvaluation k E H
local instance : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
local instance : IsAffineHom (W).X.hom := isAffineHom_of_isAffine _
attribute [local instance] AffineWeil.coefficientBaseAlgebra AffineWeil.coefficientScalarTower

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Express evaluation on the tangent kernel by the coefficient isomorphism
from the tensor product to the dual numbers, as in `WeilRestrictionRoots`. -/
private theorem eval_point (x : lieKernel W k) :
    (Lie.targetMap ev E (Lie.kernelFieldExtension (K := E) W x)).val =
      H.affinePointMap (CommAlgCat.ofHom (tensorTo k E))
        (AffineWeil.pointsEquiv k E H (DualNumber k) x.val) := by
  let a := GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of k) (Algebra.ofId k E)
  let p := (W).affinePointMap (CommAlgCat.ofHom a) x.val
  have hpt : (affineBaseChangeEquiv k E W (DualNumber E)).symm p =
      affinePointsBaseChangeMulEquiv k E (DualNumber E) W p := by
    apply (affineBaseChangeEquiv k E W (DualNumber E)).injective
    rw [MulEquiv.apply_symm_apply]
    apply Over.OverMorphism.ext
    rw [affineBaseChangeEquiv_left]
    have h := congrArg (fun z => z.left)
      ((affinePointsBaseChangeMulEquiv k E (DualNumber E) W).symm_apply_apply p)
    rw [affinePointsBaseChangeMulEquiv_symm_left] at h
    exact h.symm
  have ha : (AlgHom.liftEquiv k E (DualNumber k) (DualNumber E)) a = tensorTo k E := by
    apply Algebra.TensorProduct.ext
    · ext
    · apply DualNumber.algHom_ext
      change ((AlgHom.liftEquiv k E (DualNumber k) (DualNumber E)) a)
          (1 ⊗ₜ[k] DualNumber.eps) =
        tensorTo k E (Algebra.TensorProduct.includeRight (DualNumber.eps : DualNumber k))
      simp [a, Algebra.smul_def, GeneralLinear.DualNumber.coefficientMap_eps]
      exact GeneralLinear.DualNumber.coefficientMap_eps (Algebra.ofId k E).toRingHom
  change (affineBaseChangeEquiv k E W (DualNumber E)).symm p ≫ (ev).hom.hom = _
  rw [hpt, weilEvaluation_affinePointMap_of_tower k E H (DualNumber E) (DualNumber k) a x.val, ha]

private theorem coordinates :
    ∃ f : Additive (lieKernel W k) →ₛₗ[algebraMap k E] Additive (lieKernel H E),
      Function.Bijective f ∧
      (∀ x, (f x).toMul.val = H.affinePointMap (CommAlgCat.ofHom (tensorTo k E))
        (AffineWeil.pointsEquiv k E H (DualNumber k) x.toMul.val)) ∧
      ∀ x y, f ⁅x, y⁆ = ⁅f x, f y⁆ := by
  let a := lieKernelMapLinear W (Algebra.ofId k E)
  let b := (Lie.kernelBaseChangeLieEquiv k E W).symm
  let c := Lie.targetMapLieHom ev E
  let f : Additive (lieKernel W k) →ₛₗ[algebraMap k E] Additive (lieKernel H E) :=
    { toFun := fun x => c (b (a x))
      map_add' := by intros; rw [map_add, map_add, map_add]
      map_smul' := by intros; rw [map_smulₛₗ, map_smul, map_smul]; rfl }
  refine ⟨f, weilLieEvaluation_bijective k E H, fun x => eval_point k E H x.toMul, ?_⟩
  intro x y
  change c (b (a ⁅x, y⁆)) = ⁅c (b (a x)), c (b (a y))⁆
  have ha : a ⁅x, y⁆ = ⁅a x, a y⁆ :=
    Lie.lieKernelMapLinear_lie (G := W) (Algebra.ofId k E) x y
  rw [ha, LieEquiv.map_lie, LieHom.map_lie]

end Evaluation

variable (k E A : Type u) [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
  [Ring A] [Algebra E A] [Algebra k A] [IsScalarTower k E A]
  [FiniteDimensional E A] [Algebra.IsCentral E A] [IsSimpleRing A]

local notation "G" => AffineWeil.groupScheme k E (normOne E A)
local notation "T" => LinearMap.ker (reducedTraceLinear E A)
local instance : IsAffineHom (G).X.hom := isAffineHom_of_isAffine _

private theorem norm_tensor_map {R S : Type u} [CommRing R] [Algebra E R] [CommRing S]
    [Algebra E S] (f : R →ₐ[E] S) (x : Lie.AffinePoints (normOne E A) R) :
    (normOneAffinePointsEquiv E A _
      ((normOne E A).affinePointMap (CommAlgCat.ofHom f) x)).val.val =
      Algebra.TensorProduct.map f (AlgHom.id E A) (normOneAffinePointsEquiv E A _ x).val.val := by
  change (normOneAffinePointsEquiv E A (CommAlgCat.of (CommRingCat.of E) S)
    ((algSpec (CommRingCat.of E)).map (CommAlgCat.ofHom f).op ≫ x)).val.val = _
  rw [normOneAffinePointsEquiv_val, Category.assoc, FiniteAlgebraUnits.affinePointsEquiv_naturality]
  rfl

private theorem ground :
    ∃ e : Additive (lieKernel G k) ≃ₗ[k] T,
      (∀ x y, (e ⁅x, y⁆).val = (e x).val * (e y).val - (e y).val * (e x).val) ∧
      ∀ x, weilNormOneTensor k E A (DualNumber k) x.toMul.val =
        1 + DualNumber.eps ⊗ₜ[k] (e x).val := by
  obtain ⟨f, hf, hpt, hbr⟩ := coordinates k E (normOne E A)
  obtain ⟨e, he, hcomm⟩ := normOneLie E A
  let g : Additive (lieKernel G k) →ₗ[k] T :=
    { toFun := fun x => e (f x)
      map_add' := by intros; rw [map_add f, map_add e]
      map_smul' := by
        intros
        rw [map_smulₛₗ f, map_smul e, IsScalarTower.algebraMap_smul]
        rfl }
  refine ⟨LinearEquiv.ofBijective g (e.bijective.comp hf), ?_, ?_⟩
  · intro x y
    change (e (f ⁅x, y⁆)).val = _
    rw [hbr]
    exact hcomm _ _
  · intro x
    have hx := he (f x)
    rw [hpt, norm_tensor_map] at hx
    apply (UnitaryPoints.tensorEquiv k E A (DualNumber k)).injective
    rw [weilNormOneTensor, AlgEquiv.apply_symm_apply, map_add, map_one, UnitaryPoints.tensorEquiv_tmul]
    apply (Algebra.TensorProduct.congr (tensorEquiv k E) (AlgEquiv.refl : A ≃ₐ[E] A)).injective
    rw [map_add, map_one]
    change _ = 1 + tensorTo k E (Algebra.TensorProduct.includeRight
      (DualNumber.eps : DualNumber k)) ⊗ₜ[E] (e (f x)).val
    rw [tensorTo_includeRight, GeneralLinear.DualNumber.coefficientMap_eps]
    exact hx

private theorem tensor_natural {R S : Type u} [CommRing R] [Algebra k R] [CommRing S]
    [Algebra k S] (f : R →ₐ[k] S) (x : Lie.AffinePoints G R) :
    weilNormOneTensor k E A S (Lie.affineMap G f x) =
      Algebra.TensorProduct.map f (AlgHom.id k A) (weilNormOneTensor k E A R x) := by
  change weilNormOneTensor k E A S ((G).affinePointMap (CommAlgCat.ofHom f) x) = _
  apply (UnitaryPoints.tensorEquiv k E A S).injective
  rw [UnitaryPoints.tensorEquiv_naturality, weilNormOneTensor, weilNormOneTensor,
    AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
    AffineWeil.pointsEquiv_naturality, norm_tensor_map]

private theorem tensor_mul {R : Type u} [CommRing R] [Algebra k R]
    (x y : Lie.AffinePoints G R) :
    weilNormOneTensor k E A R (x * y) =
      weilNormOneTensor k E A R x * weilNormOneTensor k E A R y := by
  simp only [weilNormOneTensor, map_mul, Subgroup.coe_mul, Units.val_mul]

private theorem one_add_eps_mul {R S : Type u} [CommRing R] [Ring S] [Algebra R S]
    {t : R} (ht : t * t = 0) (x y : S) :
    (1 + t • x) * (1 + t • y) = 1 + t • (x + y) := by
  rw [mul_add, mul_one, add_mul, one_mul, smul_mul_assoc, mul_smul_comm,
    smul_smul, ht, zero_smul, add_zero, add_assoc, smul_add]

private theorem extend_point (i : Additive (lieKernel G k) →ₗ[k] A)
    (hi : ∀ x, weilNormOneTensor k E A (DualNumber k) x.toMul.val =
      1 + DualNumber.eps ⊗ₜ[k] i x)
    (L : Type u) [Field L] [Algebra k L] (z : L ⊗[k] Additive (lieKernel G k)) :
    weilNormOneTensor k E A (DualNumber L) (Lie.kernelScalarExtension G L z).toMul.val =
      1 + (DualNumber.eps : DualNumber L) •
        Algebra.TensorProduct.map (IsScalarTower.toAlgHom k L (DualNumber L)) (AlgHom.id k A)
          (i.baseChange L z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add]
    change weilNormOneTensor k E A (DualNumber L)
      ((Lie.kernelScalarExtension G L x).toMul.val * (Lie.kernelScalarExtension G L y).toMul.val) = _
    rw [tensor_mul, hx, hy, map_add, map_add, one_add_eps_mul (DualNumber.eps_mul_eps (R := L))]
  | tmul a x =>
    rw [Lie.kernelScalarExtension_tmul, LinearMap.baseChange_tmul, Algebra.TensorProduct.map_tmul]
    let f := GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of k) (Algebra.ofId k L)
    let t := GeneralLinear.DualNumber.epsilonScaleAlg (R := CommRingCat.of k) a
    change weilNormOneTensor k E A (DualNumber L) (Lie.affineMap G t (Lie.affineMap G f x.toMul.val)) = _
    rw [tensor_natural, tensor_natural, hi, map_add, map_one, Algebra.TensorProduct.map_tmul,
      map_add, map_one, Algebra.TensorProduct.map_tmul, TensorProduct.smul_tmul', smul_eq_mul]
    change 1 + GeneralLinear.DualNumber.epsilonScale a
      (GeneralLinear.DualNumber.coefficientMap (algebraMap k L) DualNumber.eps) ⊗ₜ[k] i x =
        1 + ((DualNumber.eps : DualNumber L) * algebraMap L (DualNumber L) a) ⊗ₜ[k] i x
    rw [GeneralLinear.DualNumber.coefficientMap_eps, GeneralLinear.DualNumber.epsilonScale_eps,
      Algebra.smul_def a (DualNumber.eps : DualNumber L), mul_comm (DualNumber.eps : DualNumber L)]

end WeilNormOneLie

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
/-- Trace-zero coordinates on a restricted norm-one group agree with the
underlying tensor of the scalar-extended tangent. -/
theorem weilNormOneLie : WeilNormOneLieStatement.{u} := by
  intro k E A _ _ _ _ _ _ _ _ _ _ _ G T
  obtain ⟨e, hb, he⟩ := WeilNormOneLie.ground k E A
  exact ⟨e, hb, WeilNormOneLie.extend_point k E A
    ((T.subtype.restrictScalars k).comp e.toLinearMap) he⟩

end Langlands.GroupScheme
