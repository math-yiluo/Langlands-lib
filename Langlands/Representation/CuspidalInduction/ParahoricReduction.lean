import Langlands.Representation.CuspidalInduction.ResidueCore
import Langlands.Representation.CuspidalInduction.IncidentReduction
import Langlands.BruhatTits.MaximalProP.FacetRadicalPreimage
import Langlands.GroupTheory.ProPCompactSubgroups

/-! Use the model at each point twice. Its kernel is pro-p, and
rigidity identifies that kernel with the one in the incident-facet theorem.
The reduction maps in the conclusion are the facet maps themselves. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal ValuativeRel
namespace CuspidalInduction.RootMotion.Actual
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Langlands.Cohomology
open Langlands.BruhatTits.IntegralModels Langlands.BruhatTits.MaximalProP
attribute [local instance] affineSource pointTopology
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G}

def PointModels (P : ParahoricBuildingData G)
    (J K : P.ReducedBuilding → ℝ≥0 → Subgroup (rationalPoints G)) : Prop :=
  ∀ y, ∃ (M : RelativeComponentModelData ↥𝒪[F] F G) (Q : SpecialFibreQuotientData M),
    Q.IsReductiveQuotient ∧ M.neutral.integralPoints = J y 0 ∧ Q.positivePoints = K y 0

theorem pro_of_models (h : ChartData P) (models : PointModels P (weak h) (strict h))
    (x : P.ReducedBuilding) (s : ℝ≥0) : IsProPSubgroup (ringChar 𝓀[F]) (strict h x s) := by
  let _ := h.metric
  let _ : Smooth G.X.hom := P.isConnectedReductive.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  obtain ⟨M,Q,hQ,_,k⟩ := models x
  have pro := Q.localField_isProP_positivePoints hQ.1
  rw [k] at pro
  exact pro.of_compact_le (h.level.antitone x zero_le) (h.level.compact x s)

theorem has_facet (x : P.ReducedBuilding) :
    ∃ C : BuildingFacet P.toValuationBuildingData, x ∈ C.val := by
  obtain ⟨g,a,rfl⟩ := P.exists_smul_apartmentMap x
  exact ⟨⟨_,g,_,⟨a,rfl⟩,rfl⟩,a,AffineRootSystem.mem_facet_self _ _,rfl⟩

variable {D : KPBuildingDatum G} (h : ChartData D.base)
    (d : D.SatisfiesGroupAxioms) (pr : PrasadRationalStatement.{u})
    (models : PointModels D.base (weak h) (strict h))
include models

theorem actual_reduction {x : D.base.ReducedBuilding}
    {C : BuildingFacet D.base.toValuationBuildingData} (hx : x ∈ C.val) :
    ReductiveReduction h (reductionAt h d pr hx) := by
  refine point_reduction h d pr (facetReductiveImage_radicalPreimage d) ?_
    (fun _ hG H _ hp => Residue.normal_trivial hG H hp) hx
  intro y
  obtain ⟨M,Q,hQ,m,k⟩ := models y
  exact ⟨M,Q,hQ,m,k,by rw [← k,Q.ker_parahoricReduction hQ.2.1]⟩

include d pr in
theorem reductions (x : D.base.ReducedBuilding) :
    ∃ (M : GroupScheme (Spec (CommRingCat.of 𝓀[F])))
      (red : weak h x 0 →* rationalPoints M), ReductiveReduction h red := by
  obtain ⟨C,hx⟩ := has_facet (P := D.base) x
  exact ⟨_,_,actual_reduction h d pr models hx⟩

end CuspidalInduction.RootMotion.Actual
