import Langlands.Representation.CuspidalInduction.ExactFinite
import Langlands.Representation.CuspidalInduction.PositiveLayer
import Langlands.Representation.CuspidalInduction.LiftedCompact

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
    {D : ParahoricBuildingData G} (h : ChartData D)
open CuspidalInduction.Cover
variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    {q : E →* rationalPoints G} (ext : Extension q)
    {x : D.ReducedBuilding} {r : ℝ≥0}
    (j : At (strict h) q r)

theorem upper_normal (x : D.ReducedBuilding) :
    (strictInPreimage j.restrict x (weak h x r)).Normal := by
  let _ := h.metric
  constructor
  intro g hg k
  have f : q k.val ∈ MulAction.stabilizer (rationalPoints G) x :=
    compact_sub D x (weak_compact_le h x r k.property)
  have m := level_move h.level j.restrict k.val x r
  rw [MulAction.mem_stabilizer_iff.mp f,level_eq] at m
  exact (m g.val).mp hg

theorem layer_finite (x : D.ReducedBuilding) (r : ℝ≥0) :
    letI := strict_normal h x r
    Finite ((weak h x r) ⧸ (strict h x r).subgroupOf (weak h x r)) := by
  let _ := h.metric
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let H := weak h x r
  let N := (strict h x r).subgroupOf H
  have o : IsOpen (H : Set (rationalPoints G)) :=
    Subgroup.isOpen_mono (strict_le_weak h x r) (h.level.isOpen x r)
  have co : CompactSpace H := isCompact_iff_compactSpace.mp
    ((compact_fixer h x).of_isClosed_subset (H.isClosed_of_isOpen o) (weak_compact_le h x r))
  have ds : DiscreteTopology (H ⧸ N) :=
    QuotientGroup.discreteTopology ((h.level.isOpen x r).preimage continuous_subtype_val)
  exact Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete

include ext in
theorem finite_cover (x : D.ReducedBuilding) :
    letI := strict_normal h x r
    letI := upper_normal h j x
    let H := weak h x r
    let M := (strict h x r).subgroupOf H
    let N := strictInPreimage j.restrict x H
    Finite ((H.comap q) ⧸ N) ∧
    ∃ d : ((H.comap q) ⧸ N) →* (H ⧸ M),
      d.comp (QuotientGroup.mk' N) = (QuotientGroup.mk' M).comp (SectionAt.down q H) ∧
      CentralExact ((QuotientGroup.mk' N).comp (kernelIn q H)) d := by
  let _ := strict_normal h x r
  let _ := upper_normal h j x
  let H := weak h x r
  let M := (strict h x r).subgroupOf H
  let _ : Finite q.ker := ext.finite
  let _ := layer_finite h x r
  obtain ⟨d,eq,a⟩ := central_layer ext j.restrict x H (QuotientGroup.mk' M)
    (QuotientGroup.mk'_surjective M) (QuotientGroup.ker_mk' M)
  exact ⟨a.finite,d,eq,a⟩

end CuspidalInduction.RootMotion.Actual
