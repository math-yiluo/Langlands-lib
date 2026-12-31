import Langlands.Representation.CuspidalInduction.NeutralFacet
import Langlands.BruhatTits.IntegralModels.DepthZeroReduction
import Langlands.BruhatTits.IntegralModels.DepthZeroInduction

/-! Reduction at a point via the actual quotient attached to its facet. -/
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

abbrev residual (D : KPBuildingDatum G) (C : BuildingFacet D.base.toValuationBuildingData) :=
  (D.quotients.quotient C).quotient

include d in
theorem residual_reductive (C : BuildingFacet D.base.toValuationBuildingData) :
    IsConnectedReductive (residual D C) :=
  (d.reductiveQuotients.facets.reductive_quotients C).2.2

def reductionAt (hx : x ∈ C.val) : weak h x 0 →* rationalPoints (residual D C) :=
  (D.quotients.quotient C).parahoricReduction.comp (Subgroup.inclusion (weak_facet h d pr hx).ge)

theorem reduction_onto (hx : x ∈ C.val) : Function.Surjective (reductionAt h d pr hx) := by
  let : HenselianLocalRing 𝒪[F] := henselianLocalRing_integer
  have hQ := d.reductiveQuotients.facets.reductive_quotients C
  intro a
  obtain ⟨g,rfl⟩ := (D.quotients.quotient C).parahoricReduction_surjective hQ.1 hQ.2.1 a
  exact ⟨⟨g.val,(weak_facet h d pr hx).le g.property⟩,rfl⟩

theorem reduction_preimage (hx : x ∈ C.val) (L : Subgroup (rationalPoints (residual D C))) :
    (L.comap (reductionAt h d pr hx)).map (weak h x 0).subtype =
      (L.comap (D.quotients.quotient C).parahoricReduction).map
        (D.models.facetModels.model C).neutral.integralPoints.subtype := by
  apply le_antisymm
  · rintro _ ⟨g,hg,rfl⟩
    exact ⟨⟨g.val,(weak_facet h d pr hx).ge g.property⟩,hg,rfl⟩
  rintro _ ⟨g,hg,rfl⟩
  exact ⟨⟨g.val,(weak_facet h d pr hx).le g.property⟩,hg,rfl⟩

theorem reduction_kernel_mem (hx : x ∈ C.val) (a : weak h x 0) :
    a ∈ (reductionAt h d pr hx).ker ↔ a.val ∈ (D.quotients.quotient C).positivePoints := by
  let g := Subgroup.inclusion (weak_facet h d pr hx).ge a
  change g ∈ (D.quotients.quotient C).parahoricReduction.ker ↔ _
  rw [(D.quotients.quotient C).ker_parahoricReduction
    (d.reductiveQuotients.facets.reductive_quotients C).2.1]
  rfl

end CuspidalInduction.RootMotion.Actual
