import Langlands.Endoscopy.Weighted.RationalLie
import Langlands.GroupScheme.IntegralModel.IwasawaCellDynamic
import Langlands.GroupScheme.Lie.AffineBracketFunctoriality

/-! # Integral normalizations of Haar measures on a unipotent radical and its Lie algebra -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie ENNReal

universe u

local instance unipotentHaarPointTop {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] : TopologicalSpace (GroupScheme.rationalPoints H) :=
  rationalPointTopology F H.X

local instance unipotentHaarPointMeasurable {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left] :
    MeasurableSpace (GroupScheme.rationalPoints H) := borel _

local instance unipotentHaarLieTop {F : Type u} [Field F] [TopologicalSpace F]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] :
    TopologicalSpace (RationalLie.Space H) := moduleTopology F _

local instance unipotentHaarLieMeasurable {F : Type u} [Field F] [TopologicalSpace F]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] :
    MeasurableSpace (RationalLie.Space H) := borel _

/-- The integral normalizations of the Haar measures used in the change of variables
`u ↦ Ad(u⁻¹) Z - Z` (Waldspurger 2009, §4.4, p. 146).

`G` is connected reductive over a nonarchimedean local field with an integral model `M`
whose special fibre is connected reductive, `χ` is a cocharacter of the model with generic
cocharacter `λ`, `U = U_G(λ)`, `𝔲 ⊆ 𝔤` is the image of the Lie algebra of `U` under the
differential of its inclusion, `K = M(𝒪)` and `𝔨` is the integral Lie lattice. Then `𝔨`
is compact and open in `𝔤`, there is a Haar measure on `U(F)` giving `U(F) ∩ K` mass one,
and there is a Haar measure on `𝔲` giving `𝔲 ∩ 𝔨` mass one. -/
def UnipotentHaarStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom],
    GroupScheme.IsConnectedReductive G →
    ∀ (M : GroupScheme.IntegralModel ↥𝒪[F] F G),
    GroupScheme.IsConnectedReductive
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group) →
    ∀ (χ : (GroupScheme.Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)
      [IsAffineHom (GroupScheme.Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)).X.hom],
    IsCompact (RationalLie.lattice M) ∧ IsOpen (RationalLie.lattice M) ∧
    (∃ du : Measure (GroupScheme.IntegralModel.subgroupFunctorPoints
        (GroupScheme.Dynamic.unipotent (M.genericCocharacter χ))),
      du.IsHaarMeasure ∧ du {t | (t : GroupScheme.rationalPoints G) ∈ M.integralPoints} = 1) ∧
    ∃ dN : Measure (LinearMap.range (GroupScheme.Lie.targetMapLinear
        (GroupScheme.Dynamic.Affine.unipotentHom (M.genericCocharacter χ)) F)),
      dN.IsAddHaarMeasure ∧ dN {N | (N : RationalLie.Space G) ∈ RationalLie.lattice M} = 1

end Langlands.Endoscopy.Weighted
