import Langlands.Representation.CuspidalInduction.LiftExits
import Langlands.Representation.CuspidalInduction.OrdinaryCarriers
import Langlands.Representation.CuspidalInduction.KSAdapter

/-! Assemble the orbit selection at the universe of cyclic models.
The metric, parahoric and strict chart assumptions are all in ChartData.
Use the local splitting only to initialize the reduction. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal
namespace CuspidalInduction.RootMotion.Actual
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Langlands.Cohomology
open Langlands.Covering.KaplanSzpruch CuspidalInduction.Cover
attribute [local instance] affineSource pointTopology
universe uk u v
variable {κ : Type uk} [Field κ]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : ParahoricBuildingData G} (h : ChartData D)
    {p : ℕ} (hp : (p : κ) ≠ 0)
    (pro : ∀ y s, IsProPSubgroup p (strict h y s))
    (fg : ZCompact.AlmostFG (Subgroup.center (rationalPoints G)))
    (contracts : ∀ P U, ProperPair G P U → Contracts P U)
    {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    {q : E →* rationalPoints G} (ext : Extension q) (χ : q.ker →* κˣ)
    (esc : Escape q (radicals (ProperPair G)))

include hp pro fg contracts ext esc in
theorem chart_choice (ks : LocalSplittingsStatement.{u,v}) :
    letI := h.metric
    SmallChoice h.level (ProperPair G) χ := by
  let _ := h.metric
  let _ := iso_smul h
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : T2Space F := BruhatTits.localField_t2Space F
  let _ : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let _ : TotallyDisconnectedSpace E :=
    (cover_properties ks D.isConnectedReductive ext).2.2.2.1.totallyDisconnectedSpace
  obtain ⟨B,op,_,⟨j⟩⟩ := uniform_section ks D.isConnectedReductive ext
  let x := D.apartmentMap (Classical.arbitrary D.Apartment)
  refine cover_of_geometry h.level (ProperPair G) χ ext x hp pro fg op j contracts esc
    D.apartmentMap ?_ (chart_generation h.level h.Z (chart h)) (arcs h)
    (fun _ => geometries h ext contracts κ)
  intro y z
  obtain ⟨e⟩ := pair h y z
  exact ⟨e.g,e.a,e.b,e.fst.symm,e.snd.symm⟩

end CuspidalInduction.RootMotion.Actual
