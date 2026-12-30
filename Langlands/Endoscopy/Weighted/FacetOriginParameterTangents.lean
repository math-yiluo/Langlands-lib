import Langlands.Endoscopy.Weighted.FacetOriginParameterSections
import Langlands.GroupScheme.IntegralModel.GenericPointGroup
import Langlands.GroupScheme.IntegralModel.LieLatticePointDescent
import Langlands.GroupScheme.IntegralModel.LieLatticeAdjoint

/-! # Universal evaluation and translated tangents of an integral model -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Endoscopy.Weighted.Facet.OriginFibre

open Langlands.GroupScheme

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 50000

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] {G : GroupScheme (Spec (CommRingCat.of K))}
    (M : IntegralModel R K G)

local notation "D" => Lie.coordinateAlgebra M.group
local notation "T" => K ⊗[R] D

/-- A single point over the base-changed algebra of the model. -/
def universalPoint : Lie.AffinePoints G T :=
  (M.genericPointMulEquiv T).symm
    ((Lie.pointCoordinates M.group).symm Algebra.TensorProduct.includeRight)

theorem eval_universalPoint {L : Type u} [CommRing L] [Algebra R L] [Algebra K L]
    [IsScalarTower R K L] (p : Lie.AffinePoints G L) (y : D →ₐ[R] L)
    (hy : Lie.pointCoordinates M.group (M.genericPointMulEquiv L p) = y) :
    Lie.affineMap G (AlgHom.liftEquiv R K D L y) (universalPoint M) = p := by
  apply (M.genericPointMulEquiv L).injective
  apply (Lie.pointCoordinates M.group).injective
  rw [hy, show Lie.affineMap G (AlgHom.liftEquiv R K D L y) (universalPoint M) =
    G.affinePointMap (CommAlgCat.ofHom (AlgHom.liftEquiv R K D L y)) (universalPoint M) by rfl,
    IntegralModel.genericPointMulEquiv_affinePointMap, Lie.pointCoordinates_naturality,
    universalPoint, MulEquiv.apply_symm_apply, Equiv.apply_symm_apply]
  ext a
  change AlgHom.liftEquiv R K D L y ((1 : K) ⊗ₜ[R] a) = y a
  rw [AlgHom.liftEquiv_tmul, one_smul]

local notation "sec" => AffineWeil.sectionsCoeffEquiv R M.group
local notation "gen" => AffineWeil.sectionsCoeffEquiv K G

theorem generic_section (s : M.integralSections) :
    M.genericPointMulEquiv K (gen (M.integralPointMap s)) =
      Lie.affineMap M.group (Algebra.ofId R K) (sec s) := by
  rw [M.sectionsCoeffEquiv_integralPointMap]
  generalize Lie.affineMap M.group (Algebra.ofId R K) (sec s) = y
  apply Over.OverMorphism.ext
  rw [IntegralModel.genericPointMulEquiv_left, Over.comp_left, Category.assoc]
  have hi : M.genericIso.hom.hom.hom.left ≫ M.genericIso.inv.hom.hom.left = 𝟙 _ :=
    congrArg (fun f => f.hom.hom.left) M.genericIso.hom_inv_id
  rw [← Category.assoc M.genericIso.hom.hom.hom.left, hi, Category.id_comp]
  exact (Lie.affineBaseChangeEquiv_left R K M.group K
    ((Lie.affineBaseChangeEquiv R K M.group K).symm y)).symm.trans
      (congrArg (fun q : Lie.AffinePoints M.group K => q.left)
        ((Lie.affineBaseChangeEquiv R K M.group K).apply_symm_apply y))

theorem eval_section (s : M.integralSections) :
    Lie.affineMap G (AlgHom.liftEquiv R K D K ((Algebra.ofId R K).comp (sectionCoordinates M s)))
      (universalPoint M) = gen (M.integralPointMap s) := by
  apply eval_universalPoint
  rw [generic_section, Lie.pointCoordinates_naturality]
  rfl

/-- Decompose a tangent over a section by right translation to the identity. -/
theorem translated_tangent (s : M.integralSections) (t : D →ₐ[R] DualNumber R)
    (ht : ∀ a, (t a).fst = sectionCoordinates M s a) :
    ∃ W : M.LieModule, Lie.pointCoordinates M.group
      (W.toMul.val * Lie.constant M.group (sec s)) = t := by
  let p := (Lie.pointCoordinates M.group).symm t
  have hr : Lie.reduction M.group p = sec s := by
    apply (Lie.pointCoordinates M.group).injective
    rw [Lie.reduction, Lie.pointCoordinates_naturality, show Lie.pointCoordinates M.group p = t from
      (Lie.pointCoordinates M.group).apply_symm_apply t]
    exact AlgHom.ext ht
  have h : p * (Lie.constant M.group (sec s))⁻¹ ∈ lieKernel M.group (CommRingCat.of R) := by
    change Lie.reduction M.group _ = 1
    rw [map_mul, map_inv, Lie.reduction_constant, hr, mul_inv_cancel]
  refine ⟨Additive.ofMul ⟨_, h⟩, ?_⟩
  change Lie.pointCoordinates M.group
    (p * (Lie.constant M.group (sec s))⁻¹ * Lie.constant M.group (sec s)) = t
  rw [inv_mul_cancel_right]
  exact (Lie.pointCoordinates M.group).apply_symm_apply t

theorem small_translated_tangent [IsLocalRing R] (s : M.integralSections) (W : M.LieModule)
    (d : R) (hd : d ∈ maximalIdeal R) (a : D) :
    (Lie.pointCoordinates M.group ((d • W).toMul.val * Lie.constant M.group (sec s)) a).snd ∈
      maximalIdeal R := by
  let f := GeneralLinear.DualNumber.epsilonScaleAlg (R := CommRingCat.of R) d
  have hf (b : DualNumber R) : (f b).snd = d * b.snd :=
    GeneralLinear.DualNumber.epsilonScale_snd d b
  have e : Lie.affineMap M.group f (Lie.constant M.group (sec s)) =
      Lie.constant M.group (sec s) := by
    rw [Lie.constant, ← Lie.affineMap_comp]
    congr 2
    exact Subsingleton.elim _ _
  change (Lie.pointCoordinates M.group
    (Lie.affineMap M.group f W.toMul.val * Lie.constant M.group (sec s)) a).snd ∈ _
  rw [← e, ← map_mul, Lie.pointCoordinates_naturality, AlgHom.comp_apply, hf]
  exact (maximalIdeal R).mul_mem_right _ hd

variable [IsAffineHom G.X.hom]

local notation "extCoeff" => GeneralLinear.DualNumber.coefficientAlgMap
  (R := CommRingCat.of R) (Algebra.ofId R K)

theorem generic_tangent (W : M.LieModule) :
    M.genericPointMulEquiv (DualNumber K) (M.lieMap W).toMul.val =
      Lie.affineMap M.group extCoeff W.toMul.val := by
  rw [← M.affineBaseChangeEquiv_lieMap]
  apply Over.OverMorphism.ext
  rw [IntegralModel.genericPointMulEquiv_left, Lie.affineBaseChangeEquiv_left, Over.comp_left,
    Category.assoc]
  rfl

theorem eval_tangent (s : M.integralSections) (t : D →ₐ[R] DualNumber R) (W : M.LieModule)
    (ht : Lie.pointCoordinates M.group (W.toMul.val * Lie.constant M.group (sec s)) = t) :
    Lie.affineMap G (AlgHom.liftEquiv R K D (DualNumber K) ((extCoeff).comp t))
      (universalPoint M) = (M.lieMap W).toMul.val * Lie.constant G (gen (M.integralPointMap s)) := by
  apply eval_universalPoint
  rw [map_mul, generic_tangent, ← ht, ← Lie.pointCoordinates_naturality,
    map_mul (Lie.affineMap M.group extCoeff)]
  apply congrArg (Lie.pointCoordinates M.group)
  apply congrArg (_ * ·)
  rw [Lie.constant, show Lie.affineMap G (TrivSqZeroExt.inlAlgHom (CommRingCat.of K) K K)
      (gen (M.integralPointMap s)) = G.affinePointMap
      (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom (CommRingCat.of K) K K))
      (gen (M.integralPointMap s)) by rfl,
    IntegralModel.genericPointMulEquiv_affinePointMap, generic_section, Lie.constant,
    ← Lie.affineMap_comp, ← Lie.affineMap_comp]
  congr 2
  exact Subsingleton.elim _ _

end Langlands.Endoscopy.Weighted.Facet.OriginFibre
