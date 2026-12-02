import Langlands.BruhatTits.IntegralModels.GeneralMorphismAxiomsUnramified
import Langlands.BruhatTits.IntegralModels.ReductiveQuotientExistence
import Langlands.BruhatTits.IntegralModels.UnramifiedFacetParabolicImageStatement
import Langlands.BruhatTits.IntegralModels.UnramifiedFacetParabolicOrderStatement
import Langlands.BruhatTits.IntegralModels.UnramifiedFacetCommonTorusStatement
import Langlands.BruhatTits.IntegralModels.UnramifiedFacetRootDatumStatement
import Langlands.BruhatTits.IntegralModels.UnramifiedFacetPositiveRadicalStatement
import Langlands.BruhatTits.IntegralModels.DepthZeroInduction
import Langlands.GroupScheme.IntegralModel.HenselianReduction
import Langlands.GroupScheme.Rational.RootReflectionExistenceProof

/-! # KP Axiom 4.1.22 for a model family described over the maximal unramified integers

This module assembles the complete KP Axiom 4.1.22 (`SatisfiesMorphismAxioms`) for a
building model family over `𝒪[F]` whose neutral models have prescribed integral points
after base change to the integers of the maximal unramified extension. The inputs are the
statement of KP Proposition 8.4.15 over the maximal unramified integers
(`UnramifiedModelKernelStatement`) and the five facet-clause statements
`UnramifiedFacet*Statement`. Everything else is proved here or in the Library.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison
open Langlands.Geometry.Building

namespace Langlands.BruhatTits.IntegralModels

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local instance morphismAxiomsUnramifiedAlgebra : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

local instance morphismAxiomsUnramifiedScalarTower :
    IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

variable (P : ParahoricBuildingData G) (R : P.toValuationBuildingData.PolysimplicialRealization)
  (T : P.toValuationBuildingData.ApartmentSplitting)
  (h1 : P.SatisfiesBuildingAxiom R) (h2 : P.HasBoundedOpenStabilizers)
  (h3 : P.SatisfiesAffineApartmentAxiom T) (h4 : P.HasRootReflections)
  (h5 : P.SatisfiesApartmentAxioms) (h6 : P.HasCompatibleApartmentFacets)
  (h7 : P.HasTitsSystem)

set_option allowUnsafeReducibility true in
attribute [local reducible] UnramifiedFacetParabolicImageStatement
  UnramifiedFacetParabolicOrderStatement UnramifiedFacetCommonTorusStatement
  UnramifiedFacetRootDatumStatement UnramifiedFacetPositiveRadicalStatement

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 400000 in
include h1 h2 h3 h4 h5 h6 h7 in
/-- **KP Axiom 4.1.22 from the unramified statements.** Let `P`, `R`, `T` satisfy the
seven predicates of the target statement, and let `C`, `A`, `e`, `a` satisfy the eight
conclusions of the apartment-compatible unramified descent. Let `M` be a building model
family over `𝒪[F]` such that, for one zero datum `E` and every index `Ω`, the base change of
the neutral model of `M.model Ω` to the maximal unramified integers has integral points
`E.zeroPoints ⊓ C.pointwiseFixer (e '' Ω)`, and every integral torus of `M` satisfies the
torus clause of Axiom 4.1.20(3). Given `UnramifiedModelKernelStatement` and the five
facet-clause statements, there are special-fibre quotients `Q` of the facet models and
relative root reflection data `ρ` with `Q.SatisfiesMorphismAxioms ρ`. -/
theorem BuildingModelFamily.exists_satisfiesMorphismAxioms_of_unramified
    (hker : UnramifiedModelKernelStatement.{u})
    (hS1 : UnramifiedFacetParabolicImageStatement.{u})
    (hS2 : UnramifiedFacetParabolicOrderStatement.{u})
    (hS3 : UnramifiedFacetCommonTorusStatement.{u})
    (hS4 : UnramifiedFacetRootDatumStatement.{u})
    (hS5 : UnramifiedFacetPositiveRadicalStatement.{u})
    (M : BuildingModelFamily P.toValuationBuildingData ↥𝒪[F])
    (C : MaximalUnramified.BuildingData F (baseChanged F (inertiaFixedField F) G))
    (A : MaximalUnramified.SemilinearApartmentData C)
    (e : P.toValuationBuildingData.ReducedBuilding → C.ReducedBuilding)
    (a : P.toValuationBuildingData.Apartment →ᵃ[ℝ] C.Apartment)
    (he_inj : Function.Injective e)
    (he_smul : ∀ (g : rationalPoints G) (z : P.toValuationBuildingData.ReducedBuilding),
      e (g • z) = rationalExtend F (inertiaFixedField F) G g • e z)
    (he_apt : ∀ w : P.toValuationBuildingData.Apartment,
      e (P.toValuationBuildingData.apartmentMap w) = C.apartmentMap (a w))
    (hA_fix : ∀ (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
        (z : P.toValuationBuildingData.ReducedBuilding),
      A.action σ (e z) = e z)
    (hA_surj : ∀ y : C.ReducedBuilding,
      (∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F, A.action σ y = y) →
        ∃ z : P.toValuationBuildingData.ReducedBuilding, e z = y)
    (hspecial : ∀ z : P.toValuationBuildingData.ReducedBuilding,
      C.IsSpecialPoint (e z) → P.toValuationBuildingData.IsSpecialPoint z)
    (hfacet : ∀ w : P.toValuationBuildingData.Apartment,
      a ⁻¹' AffineRootSystem.facet C.affineRoots (a w) =
        AffineRootSystem.facet P.toValuationBuildingData.affineRoots w)
    (hkernel : ∀ s ∈ characterValuationKernel (MaximalUnramified.valuation F)
        (baseChanged F (inertiaFixedField F) P.S.toGrp),
      ∀ w : P.toValuationBuildingData.Apartment,
        rationalPoints.map
            ((GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map P.i) s •
          e (P.toValuationBuildingData.apartmentMap w) =
            e (P.toValuationBuildingData.apartmentMap w))
    (E : UnramifiedZeroDatum F (baseChanged F (inertiaFixedField F) G))
    (hpoints : ∀ Ω : BuildingModelIndex P.toValuationBuildingData,
      (M.model Ω).neutral.baseChangeUnramified.integralPoints =
        E.zeroPoints ⊓ C.pointwiseFixer (e '' Ω.val))
    (htorus : ∀ (Ω : BuildingModelIndex P.toValuationBuildingData) (g : rationalPoints G)
      (Ωa : Set P.toValuationBuildingData.Apartment)
      (h : Ω.val = P.toValuationBuildingData.translatedApartmentMap g '' Ωa),
      (M.torus Ω g Ωa h).SatisfiesTorusClause) :
    ∃ (Q : BuildingModelQuotientFamily P.toValuationBuildingData M)
      (ρ : RelativeRootReflectionData P.toValuationBuildingData.i),
      Q.SatisfiesMorphismAxioms ρ := by
  choose Qd hQd using fun Fa : BuildingFacet P.toValuationBuildingData ↦
    SpecialFibreQuotientData.exists_isReductiveQuotient (M.facetModels.model Fa)
  obtain ⟨QF, hQF⟩ : ∃ QF : BuildingModelQuotientFamily P.toValuationBuildingData M,
      ∀ Fa, (QF.quotient Fa).IsReductiveQuotient := ⟨⟨Qd⟩, hQd⟩
  obtain ⟨ρ, -⟩ := relativeRootReflectionExistence F G
    P.toValuationBuildingData.isConnectedReductive P.toValuationBuildingData.S
    P.toValuationBuildingData.i P.toValuationBuildingData.isMaximalSplitTorus
  let : HenselianLocalRing ↥𝒪[F] := henselianLocalRing_integer
  refine ⟨QF, ρ, satisfiesGeneralMorphismAxioms_of_unramified_of_axioms P R T
    h1 h2 h3 h4 h5 h6 h7 hker M C E e a he_smul he_apt hpoints, ?_⟩
  with_reducible
    have hS1' := @hS1 F inferInstance inferInstance inferInstance inferInstance G inferInstance
      P R T h1 h2 h3 h4 h5 h6 h7 C A e a he_inj he_smul he_apt hA_fix
      hA_surj hspecial hfacet hkernel E
  with_reducible
    have hS2' := @hS2 F inferInstance inferInstance inferInstance inferInstance G inferInstance
      P R T h1 h2 h3 h4 h5 h6 h7 C A e a he_inj he_smul he_apt hA_fix
      hA_surj hspecial hfacet hkernel E
  with_reducible
    have hS3' := @hS3 F inferInstance inferInstance inferInstance inferInstance G inferInstance
      P R T h1 h2 h3 h4 h5 h6 h7 C A e a he_inj he_smul he_apt hA_fix
      hA_surj hspecial hfacet hkernel E
  with_reducible
    have hS4' := @hS4 F inferInstance inferInstance inferInstance inferInstance G inferInstance
      P R T h1 h2 h3 h4 h5 h6 h7 C A e a he_inj he_smul he_apt hA_fix
      hA_surj hspecial hfacet hkernel E
  with_reducible
    have hS5' := @hS5 F inferInstance inferInstance inferInstance inferInstance G inferInstance
      P R T h1 h2 h3 h4 h5 h6 h7 C A e a he_inj he_smul he_apt hA_fix
      hA_surj hspecial hfacet hkernel E
  have hsm : ∀ Fc : BuildingFacet P.toValuationBuildingData,
      (M.facetModels.model Fc).neutral.IsSmooth := fun Fc =>
    (M.facetModels.model Fc).neutral_smooth
  have hpt : ∀ Fc : BuildingFacet P.toValuationBuildingData,
      (M.facetModels.model Fc).neutral.baseChangeUnramified.integralPoints =
        E.zeroPoints ⊓ C.pointwiseFixer (e '' Fc.val) := fun Fc =>
    hpoints (BuildingModelIndex.ofFacet Fc)
  change QF.FacetAxiomClauses ρ
  refine ⟨hQF, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Fc Fc' h
    with_reducible
      exact (hS1' Fc Fc' h (M.facetModels.model Fc) (M.facetModels.model Fc')
        (hsm Fc) (hsm Fc') (hpt Fc) (hpt Fc') (M.facetModels.morphism Fc Fc' h)).1
  · intro Fc Fc' h g Fa Fa' hface hF hF'
    let 𝒯 : IntegralTorusData (M.facetModels.model Fc') _ _ :=
      M.torus (BuildingModelIndex.ofFacet Fc') g Fa' hF'
    have hT : 𝒯.SatisfiesTorusClause := htorus (BuildingModelIndex.ofFacet Fc') g Fa' hF'
    with_reducible
      have key := hS3' Fc Fc' g Fa Fa' hface hF hF' (M.facetModels.model Fc)
        (M.facetModels.model Fc') (hsm Fc) (hsm Fc') (hpt Fc) (hpt Fc')
        (M.facetModels.morphism Fc Fc' h) (QF.quotient Fc)
        𝒯 (hQF Fc) hT
    exact ⟨hT.1, hT.2, key.1, key.2.1⟩
  · intro Fc Fc' h g Fa Fa' hface hF hF' torus hT
    let 𝒯 : IntegralTorusData (M.facetModels.model Fc') _ _ :=
      torus
    have hclause : 𝒯.SatisfiesTorusClause := htorus (BuildingModelIndex.ofFacet Fc') g Fa' hF'
    change IsSplitTorus 𝒯.torus.toGrp at hT
    change (M.facetModels.morphism Fc Fc' h).HasApartmentLieWeightSignFormula
      P.toValuationBuildingData (QF.quotient Fc) 𝒯 hT Fa Fa'
    with_reducible
      exact (hS3' Fc Fc' g Fa Fa' hface hF hF' (M.facetModels.model Fc)
        (M.facetModels.model Fc') (hsm Fc) (hsm Fc') (hpt Fc) (hpt Fc')
        (M.facetModels.morphism Fc Fc' h) (QF.quotient Fc) 𝒯 (hQF Fc) hclause).2.2 hT
  · intro Fc Fc' h
    with_reducible
      exact (hS1' Fc Fc' h (M.facetModels.model Fc) (M.facetModels.model Fc')
        (hsm Fc) (hsm Fc') (hpt Fc) (hpt Fc') (M.facetModels.morphism Fc Fc' h)).2
  · intro Fc
    with_reducible
      exact hS2' M.facetModels (fun Fc => ⟨hsm Fc, hpt Fc⟩) Fc (QF.quotient Fc) (hQF Fc)
  · intro Fc g Fa hFa hF torus hT
    let 𝒯 : IntegralTorusData (M.facetModels.model Fc) _ _ :=
      torus
    have hclause : 𝒯.SatisfiesTorusClause := htorus (BuildingModelIndex.ofFacet Fc) g Fa hF
    change IsSplitTorus 𝒯.torus.toGrp at hT
    change HasApartmentDerivativeRootDatum P.toValuationBuildingData
      (QF.quotient Fc) 𝒯 ρ hT Fa
    with_reducible
      exact hS4' Fc g Fa hFa hF (M.facetModels.model Fc) (hsm Fc) (hpt Fc) (QF.quotient Fc)
        𝒯 ρ (hQF Fc) hclause hT
  · intro Fc Fc' h
    refine ⟨IntegralModel.reduction_surjective _ (hsm Fc),
      IntegralModel.reduction_surjective _ (hsm Fc'), ?_⟩
    with_reducible
      exact hS5' Fc Fc' h (M.facetModels.model Fc) (M.facetModels.model Fc')
        (hsm Fc) (hsm Fc') (hpt Fc) (hpt Fc') (QF.quotient Fc) (QF.quotient Fc')
        (hQF Fc) (hQF Fc')

end Langlands.BruhatTits.IntegralModels
