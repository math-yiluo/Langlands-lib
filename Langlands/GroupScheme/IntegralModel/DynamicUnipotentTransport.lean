import Langlands.GroupScheme.IntegralModel.ModelPointTransport
import Langlands.GroupScheme.IntegralModel.DynamicUnipotentCoordinates
import Langlands.GroupScheme.Dynamic.UnipotentTriangularCoordinates

/-! # Generic points of the dynamic unipotent subgroup as points of its integral model -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.IntegralModel

set_option backward.isDefEq.respectTransparency false

section General

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  {G P : GroupScheme (Spec (CommRingCat.of K))} (M : IntegralModel R K G)

local instance dynamicUnipotentTransportAffine : IsAffine M.group.X.left :=
  isAffine_of_isAffineHom M.group.X.hom

variable (χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ M.group)
  (p : P ⟶ G) (hp : IsClosedSubgroup p)
  (hχ : SubgroupFunctor.range (p ≫ M.genericIso.inv) =
    Dynamic.unipotent (Dynamic.baseChangeCocharacter (Spec.algebraMap R K) χ))
  [Smooth M.group.X.hom]
  (L : Type u) [CommRing L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]

/-- The image in the coordinates of `M` of a generic point of a subgroup modelled by the dynamic
unipotent subgroup `U_M(χ)` is the point of `U_M(χ)` given by its model point. -/
theorem modelTransport_comp_unipotent (x : P.affinePoints (CommAlgCat.of K L)) :
    M.modelTransport L (x ≫ p.hom.hom) =
      (Corepresented.affinePointsEquiv
        (Corepresented.UnipotentPrimitive.unipotentFunctor (Dynamic.Affine.cocharacter χ))
        (Corepresented.UnipotentPrimitive.unipotentCorepresentation
          (Dynamic.Affine.cocharacter χ)) (CommAlgCat.of R L)
        ((DynamicUnipotent.model M χ p hp hχ).modelPointEquiv L x)).val := by
  rw [modelTransport, MulEquiv.trans_apply,
    Hom.modelPointEquiv_comp (DynamicUnipotent.inclusion M χ p hp hχ)]
  generalize (DynamicUnipotent.model M χ p hp hχ).modelPointEquiv L x = w
  change Corepresented.affinePointsEquiv (AffineCoordinates.functor M.group)
    (AffineCoordinates.corepresentation M.group) (CommAlgCat.of R L)
    ((w ≫ (Corepresented.cutHom _ ≫ (AffineCoordinates.groupSchemeIso M.group).hom).hom.hom) ≫
      (AffineCoordinates.groupSchemeIso M.group).inv.hom.hom) = _
  rw [Grp.comp_hom_hom, ← Category.assoc, Dynamic.comp_hom_hom_comp_inv_hom]
  exact Corepresented.groupSchemeMap_affinePoints _ _ (Corepresented.cutInclusion _) w

end General

namespace DynamicUnipotent

open GaloisPointComparison
open scoped ValuativeRel

section LocalField

variable {F : Type u} [Field F] [ValuativeRel F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  (M : IntegralModel ↥𝒪[F] F G)

local instance dynamicUnipotentTransportAffineLocal : IsAffine M.group.X.left :=
  isAffine_of_isAffineHom M.group.X.hom

variable (χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group) [Smooth M.group.X.hom]

attribute [local instance] isAffine_unipotentScheme

variable [TopologicalSpace F] in
/-- A point of `U_G(λ)(F)` and the corresponding point of the corepresented dynamic unipotent
group of the model have the same image in the coordinates of `M`. -/
theorem modelTransport_subgroupMulEquiv_symm
    (t : subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter χ))) :
    M.modelTransport F (rationalCoeffEquiv F G (t : rationalPoints G)) =
      ((subgroupMulEquiv M χ).symm t).val := by
  obtain ⟨u, rfl⟩ := (subgroupMulEquiv M χ).surjective t
  rw [MulEquiv.symm_apply_apply]
  have h1 : ((subgroupMulEquiv M χ u : subgroupFunctorPoints _) : rationalPoints G) =
      rationalPoints.map (Dynamic.Affine.unipotentHom (M.genericCocharacter χ))
        ((modelPointMulEquiv M χ).symm u) := rfl
  rw [h1, rationalCoeffEquiv_map, affinePointsTarget_apply,
    modelTransport_comp_unipotent M χ _ (Dynamic.Affine.isClosedSubgroup_unipotentHom _)
      (range_unipotentHom_genericCocharacter M χ)]
  conv_rhs => rw [← (modelPointMulEquiv M χ).apply_symm_apply u]
  rfl

section Lie

variable [IsAffineHom (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)).X.hom]
  {n : ℕ} {y : Fin n → coordAlgebra M χ}
  (hy : Function.Bijective (MvPolynomial.aeval y :
    MvPolynomial (Fin n) (CommRingCat.of ↥𝒪[F]) →ₐ[CommRingCat.of ↥𝒪[F]] coordAlgebra M χ))

attribute [local instance] isAffineHom_unipotentGroup

/-- The vector of `𝔲` with linear coordinates `v` is, in the coordinates of `M`, the point of
the corepresented dynamic unipotent group over the dual numbers given by the Lie kernel point of
the model with coordinates `v`. -/
theorem modelTransport_unipotentLieEquiv (v : Fin n → F) :
    M.modelTransport (DualNumber F)
        (Additive.toMul (unipotentLieEquiv M χ hy v : Additive (lieKernel G F))).val =
      (Corepresented.lieKernelPoint
        (Corepresented.UnipotentPrimitive.unipotentCorepresentation
          (Dynamic.Affine.cocharacter χ))
        F ((modelLieCoordEquiv M χ hy F).symm v)).val := by
  have h1 : (Additive.toMul (unipotentLieEquiv M χ hy v : Additive (lieKernel G F))).val =
      (Additive.toMul (lieSpaceEquiv M χ hy v)).val ≫
        (Dynamic.Affine.unipotentHom (M.genericCocharacter χ)).hom.hom := rfl
  rw [h1, modelTransport_comp_unipotent M χ _ (Dynamic.Affine.isClosedSubgroup_unipotentHom _)
      (range_unipotentHom_genericCocharacter M χ)]
  have h2 : (Additive.toMul (lieSpaceEquiv M χ hy v)).val =
      (Additive.toMul (GenericLie.equiv ↥𝒪[F] _ ((unipotentModel M χ).genericLieEquiv
        ((modelLieCoordEquiv M χ hy F).symm v)))).val := rfl
  rw [h2, modelPointEquiv_genericLieEquiv]
  rfl

omit [IsAffineHom (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)).X.hom] in
/-- The `y`-coordinates of the point of the corepresented dynamic unipotent group given by a
Lie kernel point of the model are `ε` times its linear coordinates. -/
theorem coord_lieKernelPoint (d : Fin n → ℕ) (hd : ∀ j, 0 < d j)
    (hhom : ∀ j, y j ∈ CommutativeAlgebra.GradedLine.homog
      (Corepresented.isGrading_unipCoaction (Dynamic.Affine.cocharacter χ)) (d j))
    (X : Additive (lieKernel (unipotentModel M χ).group F)) (j : Fin n) :
    Corepresented.coord
        (Corepresented.UnipotentPrimitive.unipotentCorepresentation
          (Dynamic.Affine.cocharacter χ))
        (Corepresented.lieKernelPoint
          (Corepresented.UnipotentPrimitive.unipotentCorepresentation
            (Dynamic.Affine.cocharacter χ)) F X) (y j) =
      TrivSqZeroExt.inr (modelLieCoordEquiv M χ hy F X j) := by
  apply TrivSqZeroExt.ext
  · rw [Corepresented.fst_coord_lieKernelPoint]
    exact Corepresented.UnipotentPrimitive.coord_one_y d hhom hd j
  · rfl

end Lie

end LocalField

end DynamicUnipotent

end Langlands.GroupScheme.IntegralModel
