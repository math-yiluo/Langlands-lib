import Langlands.Representation.CuspidalInduction.PointReduction
import Langlands.GroupScheme.Dynamic.ImproperParabolic
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Rational.ParabolicFunctorCocharacter

/-! Properness is a scheme condition. Compare the full subfunctor
with its identity presentation before passing to the residue points. -/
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

include d

theorem whole_image (C : BuildingFacet D.base.toValuationBuildingData) :
    D.models.facetModels.incidentParabolicImage C (D.quotients.quotient C)
      ⟨C,facetPrecedes_refl _ C⟩ = ⊤ := by
  have ord := d.reductiveQuotients.facets.parabolic_order C
  have ht : IsParabolicFunctor (⊤ : SubgroupFunctor (residual D C)) := by
    rw [← Dynamic.parabolic_trivialCocharacter]
    exact isParabolicFunctor_dynamic_of_parabolicDynamic parabolicDynamic (residual_reductive d C) _
  obtain ⟨B,e⟩ := ord.surjective _ ht
  refine le_antisymm (fun _ _ _ => Subgroup.mem_top _) ?_
  rw [← e]
  exact ord.order_preserving _ B B.property

theorem proper_incident {P : GroupScheme (Spec (CommRingCat.of 𝓀[F]))}
    (p : P ⟶ residual D C) (hp : IsParabolicSubgroup p) (proper : ¬ IsIso p) :
    ∃ B : IncidentFacets D.base.toValuationBuildingData C, B.val ≠ C ∧
      D.models.facetModels.incidentParabolicImage C (D.quotients.quotient C) B =
        SubgroupFunctor.range p := by
  obtain ⟨B,e⟩ := (d.reductiveQuotients.facets.parabolic_order C).surjective
    (SubgroupFunctor.range p) ⟨P,p,hp,rfl⟩
  refine ⟨B,fun same => proper ?_,e⟩
  have eq : B = ⟨C,facetPrecedes_refl _ C⟩ := Subtype.ext same
  have ep : SubgroupFunctor.range p = ⊤ := by rw [← e,eq,whole_image d]
  have : IsClosedImmersion p.hom.hom.left := hp.isClosedSubgroup
  have a : (⊤ : SubgroupFunctor (residual D C)).IsRepresentedBy p :=
    ⟨Over.mono_of_mono_left _,ep⟩
  have b : (⊤ : SubgroupFunctor (residual D C)).IsRepresentedBy (𝟙 (residual D C)) :=
    ⟨inferInstance,SubgroupFunctor.range_id _⟩
  have f : (a.isoOfIsRepresentedBy b).hom = p := by
    simpa only [Category.comp_id] using a.isoOfIsRepresentedBy_hom_comp b
  rw [← f]
  infer_instance

end CuspidalInduction.RootMotion.Actual
