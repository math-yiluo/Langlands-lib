import Langlands.Endoscopy.Weighted.FacetOriginMatrices
import Langlands.GroupScheme.ChevalleyIntegral.NeutralFibres
import Langlands.GroupScheme.Lie.InnerAdjoint

/-! # The descended integral group and its generic identification at the origin -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois.Separable IsLocalRing SplitExistence
open scoped CategoryTheory.MonObj GeometricLie RationalLie Langlands.GroupScheme.Lie.FieldLie

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "O" => sepClosureIntegers F
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

open ChevalleyIntegral Opposite
open scoped ValuativeRel Matrix
attribute [local instance] originAffineExtension

namespace OriginMatrices

variable {C : Chart R P} {S : SplitChart R k} (T : OriginMatrices C S)

/-- A reductive group realizing the common matrices over the separable closure integers. -/
abbrev Realization := ChevalleyIntegral.NeutralRepresentation T.common.left (sepClosureIntegers F)

variable (M : T.Realization)

private local instance : IsAffineHom T.generic.H.X.hom := T.generic.affine
private local instance : IsAffineHom M.N.X.hom := M.red.isAffineHom

/-- The pinned isomorphism before conjugating by the chart point. -/
def pinnedIso : T.generic.H ≅ extG C.G := (C.originPin.chevalleyIso T.generic).groupIso

/-- Restore the conjugation in the chart after the pinned comparison. -/
def model : IntegralModel O K (extG C.G) := by
  have : AlgebraicGeometry.Smooth M.N.X.hom := M.red.smooth
  exact ⟨M.N,
    (M.fieldIso K T.generic).symm ≪≫ T.pinnedIso ≪≫
      (extG C.G).innerIso (sectionsEquiv C.G C.g)⟩

/-- Choose the model by extending a reductive realization over the local integers. -/
theorem exists_descended : ∃ M : T.Realization,
    HasReductiveDescent F (T.model M) := by
  classical
  let : Fintype C.originPin.rootIndex := Fintype.ofFinite _
  let : C.originPin.rootDatum.IsReduced := C.originPin.isReduced
  let : Module.Finite ℤ (characterLattice C.originPin.torus) := Module.Finite.equiv C.L.weight
  let : Algebra ↥𝒪[F] O := Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := sepClosureValuation F)
  obtain ⟨N⟩ := nonempty_neutralRepresentation T.common.left ↥𝒪[F] F
  exact ⟨N.extend O, N.N, N.red, ⟨Iso.refl _⟩⟩

private theorem constant :
    (extG C.G).constantPoint (sectionsEquiv C.G C.g)
        ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K))) =
      (Lie.affineBaseChangeEquiv F K C.G K).symm C.g := by
  have he (g : rationalPoints (extG C.G)) :
      (extG C.G).constantPoint g ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K))) =
        AffineWeil.sectionsCoeffEquiv K (extG C.G) g := by
    apply Over.OverMorphism.ext
    rw [AffineWeil.sectionsCoeffEquiv_left]
    simp [GroupScheme.constantPoint]
    exact Category.id_comp _
  rw [he, sectionsEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]

/-- Generic coefficient point attached to a point in the pinned coordinates. -/
def genericPoint (x : Lie.AffinePoints (extG C.G) K) : Lie.AffinePoints M.N K :=
  M.points K T.generic ((Lie.postIso T.pinnedIso K).symm x)

theorem genericPoint_matrix (x : Lie.AffinePoints (extG C.G) K) :
    M.rep.affineMatrix (CommAlgCat.of O K) (T.genericPoint M x) =
      modelMatrix (p := C.originPin) T.generic x := by
  rw [genericPoint, M.points_matrix, modelMatrix, Grp.comp_hom_hom, ← Category.assoc]
  rfl

/-- A section with the specified generic coefficient point maps to the conjugate
point under the integral model's generic isomorphism. -/
theorem integralPointMap_eq (s : (T.model M).integralSections) (x : Lie.AffinePoints (extG C.G) K)
    (h : Lie.affineMap M.N (Algebra.ofId O K) (AffineWeil.sectionsCoeffEquiv O M.N s) =
      T.genericPoint M x) :
    (T.model M).integralPointMap s = sectionsEquiv C.G
      (C.g * Lie.affineBaseChangeEquiv F K C.G K x * C.g⁻¹) := by
  apply (AffineWeil.sectionsCoeffEquiv K (extG C.G)).injective
  rw [IntegralModel.sectionsCoeffEquiv_integralPointMap, sectionsEquiv,
    MulEquiv.trans_apply, MulEquiv.apply_symm_apply, map_mul, map_mul, map_inv,
    MulEquiv.symm_apply_apply]
  let e := M.fieldIso K T.generic
  let z := (Lie.postIso T.pinnedIso K).symm x
  change (Lie.affineBaseChangeEquiv O K M.N K).symm
    (Lie.affineMap M.N (Algebra.ofId O K) (AffineWeil.sectionsCoeffEquiv O M.N s)) ≫
    (e.inv ≫ T.pinnedIso.hom ≫ ((extG C.G).innerIso (sectionsEquiv C.G C.g)).hom).hom.hom = _
  rw [h, genericPoint, NeutralRepresentation.points, MulEquiv.trans_apply,
    MulEquiv.symm_apply_apply]
  change (z ≫ e.hom.hom.hom) ≫
    (e.inv ≫ T.pinnedIso.hom ≫ ((extG C.G).innerIso (sectionsEquiv C.G C.g)).hom).hom.hom = _
  rw [Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id_assoc, Grp.comp_hom_hom,
    ← Category.assoc, comp_innerIso_hom, constant]
  have hz : z ≫ T.pinnedIso.hom.hom.hom = x := (Lie.postIso T.pinnedIso K).apply_symm_apply _
  rw [hz]

/-- Undo the chart conjugation and identify a tangent with a generic coefficient tangent. -/
def genericTangent (v : Additive (lieKernel C.G K)) : Additive (lieKernel M.N K) :=
  M.tangents K T.generic (Lie.targetMapLinear T.pinnedIso.inv K
    ((Lie.kernelBaseChangeLinearEquiv F K C.G K).symm (adjoint C.G K C.g⁻¹ v)))

theorem genericTangent_matrix (v : Additive (lieKernel C.G K)) :
    M.rep.kernelDifferential K (T.genericTangent M v) = T.X v := by
  rw [genericTangent, M.tangents_matrix, X_apply]
  rfl

theorem genericVector_eq (Y : (T.model M).LieModule) (v : Additive (lieKernel C.G K))
    (h : lieKernelMapLinear M.N (Algebra.ofId O K) Y = T.genericTangent M v) :
    C.genericVector (T.model M) Y = v := by
  let e := M.fieldIso K T.generic
  let a := (extG C.G).innerIso (sectionsEquiv C.G C.g)
  change Lie.kernelBaseChangeLinearEquiv F K C.G K (GenericLie.equiv O (extG C.G)
    ((T.model M).lieMap Y)) = v
  rw [IntegralModel.lieMap_apply, IntegralModel.genericLieEquiv,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  change Lie.kernelBaseChangeLinearEquiv F K C.G K
    (Lie.targetMapLinear (e.inv ≫ T.pinnedIso.hom ≫ a.hom) K
      ((Lie.kernelBaseChangeLinearEquiv O K M.N K).symm
        (lieKernelMapLinear M.N (Algebra.ofId O K) Y))) = v
  rw [h, genericTangent, NeutralRepresentation.tangents, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, Lie.targetMapLinear_comp, LinearMap.comp_apply]
  change Lie.kernelBaseChangeLinearEquiv F K C.G K
    (Lie.targetMapLinear (T.pinnedIso.hom ≫ a.hom) K
      (Lie.targetMapLinear e.inv K (Lie.targetMapLinear e.hom K _))) = v
  rw [Lie.targetMapLinear_hom_inv, Lie.targetMapLinear_comp, LinearMap.comp_apply,
    Lie.targetMapLinear_inv_hom]
  unfold a
  rw [Lie.targetMapLinear_innerIso, constant, Lie.kernelBaseChangeLinearEquiv_adjoint,
    MulEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

end OriginMatrices
end Langlands.Endoscopy.Weighted.Facet
