import Langlands.Representation.CuspidalInduction.OrientedChart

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
open ValuationBuildingData AffineRootSystem
attribute [local instance] metricRootFintype RootTranslationMetric.normedAddCommGroup
  RootTranslationMetric.normedSpace RootTranslationMetric.innerProductSpace
  apartmentMetricSpace apartmentNormedAddTorsor RootTranslationMetric.finiteDimensional

variable (iw : IwasawaDecompositionStatement.{u})
    (generic : GenericMinimalParabolicStatement.{u})
    (conj : MinimalParabolicConjugacyStatement.{u})
    (contains : ParabolicContainsMinimalStatement.{u})
variable {κ V : Type*} [Field κ] [AddCommGroup V] [Module κ V]
    {π : Representation κ (rationalPoints G) V}
    {p : D.ReducedBuilding} {W : Submodule κ V}
    {P : GroupScheme (Spec (CommRingCat.of F))} (i : P ⟶ G) (hi : IsParabolicSubgroup i)
include iw generic conj contains hi

theorem parabolic_vanishing {r : ℝ≥0} (hr : 0 < r) (dr : r ≤ depth π (strict h))
    (sub : W ≤ fixedVectors π (strict h p r)) :
    W ⊓ fixedVectors π (weak h p r ⊓ (rationalPoints.map i).range) = ⊥ := by
  let _ := h.metric
  exact h.level.vanishing hr dr
    (parabolic_shift h (parabolic_direction h iw generic conj contains p i hi) hr) sub

variable [IsTopologicalGroup (rationalPoints G)]
    {O : Set (D.ReducedBuilding × Submodule κ V)}
    (real : Realizes π (strict h) O) (hit : (p,W) ∈ O)
include real hit

theorem equation_12_1 (hr : 0 < depth π (strict h)) :
    W ⊓ fixedVectors π (weak h p (depth π (strict h)) ⊓ (rationalPoints.map i).range) = ⊥ := by
  let _ := h.metric
  exact parabolic_vanishing h iw generic conj contains i hi hr le_rfl (h.level.orbit_strict real hit)

theorem nontrivial_on_parabolic (hr : 0 < depth π (strict h))
    (χ : weak h p (depth π (strict h)) →* κˣ)
    {z : V} (hz : z ∈ W) (nz : z ≠ 0)
    (eigen : ∀ g, π g.val z = (χ g : κ) • z) :
    ∃ g, g.val ∈ (rationalPoints.map i).range ∧ χ g ≠ 1 := by
  let _ := h.metric
  exact h.level.character_detects real hit hr
    (parabolic_shift h (parabolic_direction h iw generic conj contains p i hi) hr) χ hz nz eigen

end CuspidalInduction.RootMotion.Actual
