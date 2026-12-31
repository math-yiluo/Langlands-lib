import Langlands.Representation.CuspidalInduction.ProperIncident
import Langlands.Representation.CuspidalInduction.FacetKernel

/-! Transport the exact incident-image statement to an arbitrary
scheme presentation of the proper parabolic and its radical. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal ValuativeRel
namespace CuspidalInduction.RootMotion.Actual
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Filter Topology
attribute [local instance] affineSource pointTopology
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : KPBuildingDatum G} (h : ChartData D.base)
    (d : D.SatisfiesGroupAxioms) (pr : PrasadRationalStatement.{u})
open Langlands.BruhatTits.IntegralModels
variable {C : BuildingFacet D.base.toValuationBuildingData} {x : D.base.ReducedBuilding}

variable (preimage : ∀ (Fa Fb : BuildingFacet D.base.toValuationBuildingData)
    (i : FacetPrecedes D.base.toValuationBuildingData Fa Fb)
    (U : GroupScheme (Spec (CommRingCat.of 𝓀[F])))
    (j : U ⟶ (D.models.facetModels.morphism Fa Fb i).reductiveImage
      (D.quotients.quotient Fa)), IsUnipotentRadical j →
    (((rationalPoints.map
      (j ≫ (D.models.facetModels.morphism Fa Fb i).reductiveImageInclusion
        (D.quotients.quotient Fa))).range.comap
      (D.quotients.quotient Fa).parahoricReduction).map
      (D.models.facetModels.model Fa).neutral.integralPoints.subtype) =
        (D.quotients.quotient Fb).positivePoints)
include preimage d

theorem incident_radical (B : Subgroup (rationalPoints (residual D C)))
    (test : B ∈ Cover.radicals (ProperPair (residual D C))) :
    ∃ L : BuildingFacet D.base.toValuationBuildingData, L ≠ C ∧
      ((B.comap (D.quotients.quotient C).parahoricReduction).map
        (D.models.facetModels.model C).neutral.integralPoints.subtype) =
          (D.quotients.quotient L).positivePoints := by
  obtain ⟨_,P,U,p,r,hp,proper,hr,_,rfl⟩ := test
  obtain ⟨L,ne,im⟩ := proper_incident d p hp proper
  let Q := D.quotients.quotient C
  let φ := D.models.facetModels.morphism C L.val L.property
  let j := φ.reductiveImageInclusion Q
  have : IsClosedImmersion p.hom.hom.left := hp.isClosedSubgroup
  have a : (SubgroupFunctor.range p).IsRepresentedBy p :=
    ⟨Over.mono_of_mono_left _,rfl⟩
  have : Mono j.hom.hom := inferInstanceAs (Mono (SchematicImage.inclusionOver _))
  have b : (SubgroupFunctor.range p).IsRepresentedBy j := ⟨inferInstance,im⟩
  let e : P ≅ φ.reductiveImage Q := a.isoOfIsRepresentedBy b
  have eq : e.hom ≫ j = p := a.isoOfIsRepresentedBy_hom_comp b
  have re : (r ≫ e.hom) ≫ (D.models.facetModels.morphism C L.val L.property).reductiveImageInclusion
      (D.quotients.quotient C) = r ≫ p := by
    rw [Category.assoc]
    exact congrArg (r ≫ ·) eq
  have pre := preimage C L.val L.property U (r ≫ e.hom) (hr.1.comp_iso e)
  rw [re] at pre
  exact ⟨L.val,ne,pre⟩

variable (models : ∀ y : D.base.ReducedBuilding,
    ∃ (M : RelativeComponentModelData ↥𝒪[F] F G) (Q : SpecialFibreQuotientData M),
      Q.IsReductiveQuotient ∧ M.neutral.integralPoints = weak h y 0 ∧
        Q.positivePoints = strict h y 0 ∧
        Q.parahoricReduction.ker = (strict h y 0).subgroupOf M.neutral.integralPoints)
    (noNormal : ∀ A : GroupScheme (Spec (CommRingCat.of 𝓀[F])), IsConnectedReductive A →
      ∀ H : Subgroup (rationalPoints A), H.Normal → IsPGroup (ringChar 𝓀[F]) H → H = ⊥)
include models noNormal pr

theorem point_reduction (hx : x ∈ C.val) :
    ReductiveReduction h (reductionAt h d pr hx) :=
  facet_reduction h d pr models noNormal hx (incident_radical d preimage)

end CuspidalInduction.RootMotion.Actual
