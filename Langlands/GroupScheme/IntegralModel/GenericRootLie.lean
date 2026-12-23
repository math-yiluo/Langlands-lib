import Langlands.GroupScheme.IntegralModel.StrictHenselianModelPinning
import Langlands.GroupScheme.IntegralModel.LieLattice
import Langlands.GroupScheme.Reductive.AffineRootLieDerivative
import Langlands.GroupScheme.Reductive.LocalSplitRootBaseChange
import Langlands.GroupScheme.Dynamic.AdjointDeterminantModelIndependence

/-! # Differentials of integral root maps -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.IntegralModel

open LocalSplitCell LocalSplitRootBaseChange

/-- The additive group is affine over its base. -/
local instance gaAffine (A : Type u) [CommRing A] : IsAffineHom (Ga A).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of A) 1

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] (N : IntegralModel R K G)

omit [IsAffineHom G.X.hom] in
/-- The tangent vector of the base change of an integral map from `𝔾ₐ` is the coefficient
change of the integral tangent vector. -/
theorem kernelBaseChange_targetMap_baseChangeRoot (u : Ga R ⟶ N.group) :
    Lie.kernelBaseChangeLinearEquiv R K N.group K
        (Lie.targetMapLinear (baseChangeRoot K u) (CommRingCat.of K)
          (gaEpsilon (R := K) (CommRingCat.of K))) =
      lieKernelMapLinear N.group (Algebra.ofId R K)
        (Lie.targetMapLinear u (CommRingCat.of R) (gaEpsilon (R := R) (CommRingCat.of R))) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [lieKernelMapLinear_val_of_val u (Algebra.ofId R K) _ (targetMap_gaEpsilon_val u _)]
  change (Lie.affineBaseTestIso R K (DualNumber K)).inv ≫
      GroupScheme.baseChangePointsEquiv (algebraBaseMap R K) N.group _
        ((Lie.targetMapLinear (baseChangeRoot K u) (CommRingCat.of K)
          (gaEpsilon (R := K) (CommRingCat.of K))).toMul.val) = _
  rw [targetMap_gaEpsilon_val, baseChangePointsEquiv_rootPoint, comp_rootPoint]
  rfl

/-- The Lie map sends the tangent vector of an integral map from `𝔾ₐ` to the tangent vector
of its generic root map. -/
theorem lieMap_targetMap_gaEpsilon (u : Ga R ⟶ N.group) :
    N.lieMap (Lie.targetMapLinear u (CommRingCat.of R) (gaEpsilon (R := R) (CommRingCat.of R))) =
      (GenericLie.equiv R G).symm (Lie.targetMapLinear (N.genericRootHom u) (CommRingCat.of K)
        (gaEpsilon (R := K) (CommRingCat.of K))) := by
  rw [lieMap_apply, ← kernelBaseChange_targetMap_baseChangeRoot, genericLieEquiv,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    genericRootHom_eq]
  apply congrArg (GenericLie.equiv R G).symm
  apply Additive.toMul.injective
  apply Subtype.ext
  exact Category.assoc _ _ _

omit [IsDomain R] [IsFractionRing R K] [IsAffineHom G.X.hom] in
/-- The tangent vector `ε` of `𝔾ₐ` is nonzero over a nontrivial coefficient ring. -/
theorem gaEpsilon_ne_zero (A : Type u) [CommRing A] [Algebra R A] [Nontrivial A] :
    gaEpsilon (R := R) A ≠ 0 := by
  intro h
  have hv := congrArg (fun Y : Additive (lieKernel (Ga R) A) => Y.toMul.val) h
  rw [gaEpsilon_val] at hv
  have hc := congrArg gaCoord hv
  have h0 : gaCoord ((0 : Additive (lieKernel (Ga R) A)).toMul.val) = 0 := by
    change (VectorGroup.coordinates (CommRingCat.of R) 1 _ 1).toAdd 0 = 0
    rw [map_one]
    rfl
  rw [h0, rootPoint, Grp.id_hom_hom, Category.comp_id] at hc
  change (VectorGroup.coordinates (CommRingCat.of R) 1 _
    (VectorGroup.scalarPoint (CommRingCat.of R) _ (dualSection A 1))).toAdd 0 = 0 at hc
  rw [VectorGroup.coordinates_scalarPoint] at hc
  have h1 : dualSection (R := R) A 1 = dualSection A 0 := by
    rw [hc, dualSection, TrivSqZeroExt.inr_zero, map_zero]
    rfl
  exact one_ne_zero (dualSection_injective A h1)

omit [IsAffineHom G.X.hom] in
/-- The tangent vector of a monomorphic integral map from `𝔾ₐ` is not divisible by an element
of the maximal ideal. -/
theorem targetMap_ne_smul_of_mono [IsLocalRing R] (u : Ga R ⟶ N.group) [Mono u.hom.hom]
    {r : R} (hr : r ∈ IsLocalRing.maximalIdeal R) (Y : N.LieModule) :
    Lie.targetMapLinear u (CommRingCat.of R) (gaEpsilon (R := R) (CommRingCat.of R)) ≠ r • Y := by
  intro h
  let q : CommRingCat.of R →ₐ[CommRingCat.of R] IsLocalRing.ResidueField R :=
    Algebra.ofId R (IsLocalRing.ResidueField R)
  have h1 := congrArg (lieKernelMapLinear N.group q) h
  rw [← lieKernelTargetLinear_map, map_smulₛₗ] at h1
  have hq : q.toRingHom r = 0 := (IsLocalRing.residue_eq_zero_iff r).mpr hr
  rw [hq, zero_smul] at h1
  have h2 : lieKernelMapLinear (Ga R) q (gaEpsilon (R := R) (CommRingCat.of R)) =
      gaEpsilon (R := R) (IsLocalRing.ResidueField R) := by
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [lieKernelMapLinear_val_of_val (𝟙 (Ga R)) q _ (gaEpsilon_val _), gaEpsilon_val]
  rw [h2] at h1
  apply gaEpsilon_ne_zero (R := R) (IsLocalRing.ResidueField R)
  apply Lie.targetMapLinear_injective u (IsLocalRing.ResidueField R)
  rw [h1, map_zero]

end Langlands.GroupScheme.IntegralModel
