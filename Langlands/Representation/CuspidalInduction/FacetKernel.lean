import Langlands.Representation.CuspidalInduction.ModelComparison
import Langlands.Representation.CuspidalInduction.ResidualCover

/-! Pass from a model with the prescribed strict subgroup to the
specific facet model, and identify the finite group by the first isomorphism
theorem. The models hypothesis has the exact last conjunct of the
building topology statement. -/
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

variable (models : ∀ y : D.base.ReducedBuilding,
    ∃ (M : RelativeComponentModelData ↥𝒪[F] F G) (Q : SpecialFibreQuotientData M),
      Q.IsReductiveQuotient ∧ M.neutral.integralPoints = weak h y 0 ∧
        Q.positivePoints = strict h y 0 ∧
        Q.parahoricReduction.ker = (strict h y 0).subgroupOf M.neutral.integralPoints)
    (noNormal : ∀ A : GroupScheme (Spec (CommRingCat.of 𝓀[F])), IsConnectedReductive A →
      ∀ H : Subgroup (rationalPoints A), H.Normal → IsPGroup (ringChar 𝓀[F]) H → H = ⊥)
include models noNormal d pr

theorem strict_facet (hx : x ∈ C.val) :
    (D.quotients.quotient C).positivePoints = strict h x 0 := by
  obtain ⟨M,Q,hQ,mw,pos,_⟩ := models x
  exact (model_rigidity _ Q D.base.isConnectedReductive
    (d.reductiveQuotients.facets.reductive_quotients C) hQ
    ((weak_facet h d pr hx).trans mw.symm) noNormal).trans pos

theorem reduction_kernel (hx : x ∈ C.val) :
    (reductionAt h d pr hx).ker = (strict h x 0).subgroupOf (weak h x 0) := by
  ext g
  rw [reduction_kernel_mem,strict_facet h d pr models noNormal hx]
  rfl

theorem finite_residual (hx : x ∈ C.val) : Finite (rationalPoints (residual D C)) := by
  have eq := reduction_kernel h d pr models noNormal hx
  have fin : Finite ((weak h x 0) ⧸ (reductionAt h d pr hx).ker) := by
    rw [eq]
    exact layer_finite h x 0
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivOfSurjective _
    (reduction_onto h d pr hx)).toEquiv

theorem facet_reduction (hx : x ∈ C.val)
    (inc : ∀ B ∈ Cover.radicals (ProperPair (residual D C)),
      ∃ L : BuildingFacet D.base.toValuationBuildingData, L ≠ C ∧
        ((B.comap (D.quotients.quotient C).parahoricReduction).map
          (D.models.facetModels.model C).neutral.integralPoints.subtype) =
            (D.quotients.quotient L).positivePoints) :
    ReductiveReduction h (reductionAt h d pr hx) := by
  refine ⟨residual_reductive d C,finite_residual h d pr models noNormal hx,
    reduction_onto h d pr hx,reduction_kernel h d pr models noNormal hx,?_⟩
  intro B hB
  obtain ⟨L,n,e⟩ := inc B hB
  obtain ⟨y,hy,ne⟩ := other_facet h hx L n
  refine ⟨y,ne,?_⟩
  rw [Cover.Incident,reduction_preimage,e,strict_facet h d pr models noNormal hy]

end CuspidalInduction.RootMotion.Actual
