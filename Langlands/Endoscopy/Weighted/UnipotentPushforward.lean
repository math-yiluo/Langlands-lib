import Langlands.Endoscopy.Weighted.RationalLie
import Langlands.GroupScheme.IntegralModel.IwasawaCellDynamic
import Langlands.GroupScheme.Lie.AffineBracketFunctoriality

/-! # Change of variables from the unipotent radical to its Lie algebra -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie ENNReal

universe u

local instance unipotentPointTop {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] : TopologicalSpace (GroupScheme.rationalPoints H) :=
  rationalPointTopology F H.X

local instance unipotentPointMeasurable {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] : MeasurableSpace (GroupScheme.rationalPoints H) := borel _

local instance lieSpaceTop {F : Type u} [Field F] [TopologicalSpace F]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] :
    TopologicalSpace (RationalLie.Space H) := moduleTopology F _

local instance lieSpaceMeasurable {F : Type u} [Field F] [TopologicalSpace F]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] :
    MeasurableSpace (RationalLie.Space H) := borel _

/-- The Lie algebra of the dynamic unipotent radical `U_G(λ)` of the generic cocharacter
`λ` of an integral cocharacter `χ`, as the image of the differential of its inclusion. -/
def unipotentLie {F : Type u} [Field F] [ValuativeRel F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom]
    (M : GroupScheme.IntegralModel ↥𝒪[F] F G)
    (χ : (GroupScheme.Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)
    [IsAffineHom (GroupScheme.Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)).X.hom] :
    Submodule F (RationalLie.Space G) :=
  LinearMap.range (GroupScheme.Lie.targetMapLinear
    (GroupScheme.Dynamic.Affine.unipotentHom (M.genericCocharacter χ)) F)

/-- The differential of the inclusion of the Levi `Z_G(λ)`, as a Lie algebra map. -/
def leviLie {F : Type u} [Field F] [ValuativeRel F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom]
    (M : GroupScheme.IntegralModel ↥𝒪[F] F G)
    (χ : (GroupScheme.Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)
    [IsAffineHom (M.cellLevi χ).X.hom] :
    RationalLie.Space (M.cellLevi χ) →ₗ⁅F⁆ RationalLie.Space G :=
  GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F

/-- The change of variables `u ↦ Ad(u⁻¹) Z - Z` from the unipotent radical to its Lie
algebra (Waldspurger 2009, §4.4, p. 146).

`G` is connected reductive with a hyperspecial integral model `M`, `χ` is a cocharacter of
the model with generic cocharacter `λ`, `U = U_G(λ)` and `𝔲` is its Lie algebra. The Haar
measure `du` on `U(F)` gives mass one to `U(F) ∩ K` and the Haar measure `dN` on `𝔲` gives
mass one to `𝔲` meeting the integral Lie lattice. For `Z` in the Lie algebra of the Levi
`Z_G(λ)` such that `ad Z` is invertible on `𝔲`, the image of `du` under
`u ↦ Ad(u⁻¹) Z - Z` is `|det(ad Z | 𝔲)|⁻¹ dN`. -/
def UnipotentPushforwardStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom],
    GroupScheme.IsConnectedReductive G →
    ∀ (M : GroupScheme.IntegralModel ↥𝒪[F] F G),
    GroupScheme.IsConnectedReductive
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group) →
    ∀ (χ : (GroupScheme.Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)
      [IsAffineHom (M.cellLevi χ).X.hom]
      [IsAffineHom (GroupScheme.Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)).X.hom]
      (du : Measure (GroupScheme.IntegralModel.subgroupFunctorPoints
        (GroupScheme.Dynamic.unipotent (M.genericCocharacter χ)))) [du.IsHaarMeasure],
    du {t | (t : GroupScheme.rationalPoints G) ∈ M.integralPoints} = 1 →
    ∀ (dN : Measure (unipotentLie M χ)) [dN.IsAddHaarMeasure],
    dN {N | (N : RationalLie.Space G) ∈ RationalLie.lattice M} = 1 →
    ∀ (z : RationalLie.Space (M.cellLevi χ))
      (hu : ∀ N ∈ unipotentLie M χ, LieAlgebra.ad F _ (leviLie M χ z) N ∈ unipotentLie M χ),
      LinearMap.det ((LieAlgebra.ad F _ (leviLie M χ z)).restrict hu) ≠ 0 →
    ∀ φ : RationalLie.Space G → ℝ≥0∞, Measurable φ →
      ∫⁻ t, φ ((t : GroupScheme.rationalPoints G)⁻¹ • leviLie M χ z - leviLie M χ z) ∂du =
        ENNReal.ofReal (LocalField.residueNormalizedAbsoluteValue F
            (LinearMap.det ((LieAlgebra.ad F _ (leviLie M χ z)).restrict hu)))⁻¹ *
          ∫⁻ N, φ N ∂dN

end Langlands.Endoscopy.Weighted
