import Langlands.Representation.CuspidalInduction.ApartmentTrip
import Langlands.Representation.CuspidalInduction.ZeroCrossing
/-! From ordinary top-carrier chart data to the geometric route
consumed by the zero-depth Jacquet comparison. The support need not
be convex. It is tested only along the specified segment. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
namespace CuspidalInduction.RootMotion
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : ParahoricBuildingData G}


open AffineRootSystem ValuationBuildingData
open Langlands.GroupScheme.RealTorusSpace
open scoped NNReal
attribute [local instance] affineSource pointTopology
namespace Slice
variable {Z : D.CentralizerFiltration} {K : D.ReducedBuilding → Subgroup (rationalPoints G)}
    {r : ℝ≥0} (B : Slice D Z r K) (P : Plane D) {y z : D.Apartment}
    {w : TranslationSpace D.i}
open scoped RealInnerProductSpace
attribute [local instance] metricRootFintype RootTranslationMetric.normedAddCommGroup
  RootTranslationMetric.normedSpace RootTranslationMetric.innerProductSpace
  apartmentMetricSpace apartmentNormedAddTorsor RootTranslationMetric.finiteDimensional

namespace Trip
universe a
variable {P} (T : Trip P) (A : Slice D Z 0 K)
    (tr : Connected.Transport D) {x : D.ReducedBuilding}
    [TopologicalSpace D.ReducedBuilding] [T2Space D.ReducedBuilding]
    {X : Type a} [PartialOrder X] {cell : D.ReducedBuilding → X}
    {line : D.ReducedBuilding → D.ReducedBuilding → ℝ → D.ReducedBuilding}
    (C : Patches cell line (TranslationSpace D.i))
    (whole : C.Whole) (cont : ∀ M ∈ C.pieces, ContinuousOn M.f M.K.support) (fin : FiniteCells cell)
    {R : Set D.ReducedBuilding}

def Charted (R : Set D.ReducedBuilding) (i : ℕ) : Prop :=
  let H := T.cuts i
  ∃ M ∈ C.pieces, (∀ a ∈ M.K.support, M.f a = D.apartmentMap (a +ᵥ H.x)) ∧
    (∀ a : TranslationSpace D.i, ‖a‖ = ‖T.coord i -ᵥ H.x‖ → a ∈ M.K.support) ∧
    ∃ f : M.K.Face, T.coord i -ᵥ H.x ∈ f.region ∧ f.val = H.H ∧
      Module.finrank ℝ (vectorSpan ℝ H.S) + 1 = f.dim ∧
      (∀ a ∈ H.S, ⟪T.normal i,a⟫ = 0) ∧ f.dim = (C.strata whole cont fin).dim R

include tr
variable (equiv : ∀ (g : rationalPoints G) a b r, r ∈ Set.Icc (0:ℝ) 1 →
      line (g • a) (g • b) r = g • line a b r)
    (inv : ∀ g : rationalPoints G, ∀ t ∈ R, g • t ∈ R)

include equiv inv

set_option maxHeartbeats 900000 in
theorem clear_at (FZ : RootData Z) (i : ℕ) (chart : T.Charted C whole cont fin R i) :
    T.ClearAt (Z := Z) (alongSegment line) R i := by
  obtain ⟨M,hM,map,large,f,hy,e,dim,ortho,top⟩ := chart
  let H := T.cuts i
  have same : f.val = H.H := e
  have wall : H.S ⊆ f.val := by rw [same]; exact H.wall
  have dir : T.normal i ∈ vectorSpan ℝ f.val := by rw [same]; exact H.dir
  have inside : ∀ a ∈ f.val, a +ᵥ H.x ∈ facetClosure D.affineRoots (T.coord i) := by
    rw [same];exact H.inside
  exact Connected.zero_crossing tr FZ C whole cont fin M hM map large f hy inside wall dim H.hx
    H.near dir ortho H.wall' H.inside' H.dir' H.back H.forth equiv inv top

theorem verified_route (matchStart : K (T.point 0) = K x)
    (charts : ∀ i, T.Charted C whole cont fin R i) :
    (T.route A matchStart).Geometry (alongSegment line) R :=
  T.geometry A matchStart (alongSegment line) R
    (fun i => T.clear_at tr C whole cont fin equiv inv A.data i (charts i))

end Trip
end Slice
end CuspidalInduction.RootMotion
