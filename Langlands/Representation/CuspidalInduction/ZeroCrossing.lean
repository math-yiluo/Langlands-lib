import Langlands.Representation.CuspidalInduction.TopSpan
import Langlands.Representation.CuspidalInduction.WallStep
import Langlands.Representation.CuspidalInduction.KPPanel
import Langlands.Representation.CuspidalInduction.RealOrder

/-! The geometric panel criterion at strict depth zero. This version
contains no factorization, separation, swap or radical-level hypotheses. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
namespace CuspidalInduction.Connected
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : ParahoricBuildingData G}


open AffineRootSystem ValuationBuildingData
variable {x y : D.Apartment}

open scoped RealInnerProductSpace
attribute [local instance] metricRootFintype RootTranslationMetric.normedAddCommGroup
  RootTranslationMetric.normedSpace RootTranslationMetric.innerProductSpace
  apartmentMetricSpace apartmentNormedAddTorsor RootTranslationMetric.finiteDimensional

variable (tr : Transport D)
include tr
open RootMotion
universe w
open Langlands.Topology.Polyhedral

set_option maxHeartbeats 1400000 in
theorem zero_crossing [TopologicalSpace D.ReducedBuilding] [T2Space D.ReducedBuilding]
    {Z : D.CentralizerFiltration} (A : RootData Z)
    {z : D.Apartment}
    {X : Type w} [PartialOrder X] {cell : D.ReducedBuilding → X}
    {line : D.ReducedBuilding → D.ReducedBuilding → ℝ → D.ReducedBuilding}
    (C : Patches cell line (TranslationSpace D.i))
    (whole : C.Whole) (cont : ∀ M ∈ C.pieces, ContinuousOn M.f M.K.support) (fin : FiniteCells cell)
    (M : OldPatch cell line (TranslationSpace D.i)) (hM : M ∈ C.pieces)
    (chart : ∀ a ∈ M.K.support, M.f a = D.apartmentMap (a +ᵥ x))
    (large : ∀ a : TranslationSpace D.i, ‖a‖ = ‖y -ᵥ x‖ → a ∈ M.K.support)
    (B : M.K.Face) (hy : y -ᵥ x ∈ B.region)
    (inside : ∀ w ∈ B.val, w +ᵥ x ∈ facetClosure D.affineRoots y)
    {S : Set (TranslationSpace D.i)} (wall : S ⊆ B.val)
    (dim : Module.finrank ℝ (vectorSpan ℝ S) + 1 = B.dim)
    (hx : 0 ∈ S) (near : ∀ a ∈ S, a +ᵥ x ∈ facetClosure D.affineRoots x)
    {v : TranslationSpace D.i} (hv : v ∈ vectorSpan ℝ B.val) (ortho : ∀ a ∈ S, ⟪v,a⟫ = 0)
    {H' : Set (TranslationSpace D.i)} (wall' : S ⊆ H')
    (inside' : ∀ w ∈ H', w +ᵥ x ∈ facetClosure D.affineRoots z)
    (hv' : v ∈ vectorSpan ℝ H')
    (back : ∃ w ∈ vectorSpan ℝ S, ∃ r : ℝ, 0 < r ∧ y -ᵥ x = w + r • (-v))
    (forth : ∃ w ∈ vectorSpan ℝ S, ∃ r : ℝ, 0 < r ∧ z -ᵥ x = w + r • v)
    (equiv : ∀ (g : rationalPoints G) a b r, r ∈ Set.Icc (0:ℝ) 1 →
      line (g • a) (g • b) r = g • line a b r)
    {R : Set D.ReducedBuilding} (inv : ∀ g : rationalPoints G, ∀ t ∈ R, g • t ∈ R)
    (maximal : B.dim = (C.strata whole cont fin).dim R)
    (m : rationalPoints G) (hm : m ∈ positive D.i v ⊓ Z.moyPrasadPlus z 0)
    (small : m ∉ positive D.i v ⊓ Z.moyPrasadPlus y 0)
    (path : alongSegment line (m • D.apartmentMap y) (D.apartmentMap y) ⊆ R) :
    Switch (positive D.i v ⊓ Z.moyPrasadPlus z 0)
      (positive D.i (-v) ⊓ Z.moyPrasadPlus y 0) m := by
  have outgoing := side_identity A hx wall' near inside' hv' forth (strict_order A z 0 v)
  have incoming := side_identity A hx wall near inside ((vectorSpan ℝ B.val).neg_mem hv) back
    (strict_order A y 0 (-v))
  have groups := group_at_wall A tr (wall hx) inside hv incoming outgoing
    (A.normalizes_opposite v) (separate (P := D) v) (strict_order A y 0 v)
  have face : x ∈ facetClosure D.affineRoots y := by simpa using inside _ (wall hx)
  refine wall_step A tr wall dim hx near (B.region_subset hy) face hv ortho groups
    (C.segments whole cont) equiv inv ?_ m hm small path
  intro t radius supported
  have ht := large (t -ᵥ x) radius
  apply C.span_of_support whole cont fin M hM B hy ht maximal
  rw [chart _ (B.subset_support (B.region_subset hy)),chart _ ht,vsub_vadd,vsub_vadd]
  exact supported

end CuspidalInduction.Connected
