import Langlands.Representation.CuspidalInduction.TripTest
import Langlands.Representation.CuspidalInduction.ProperConjugate

/-! The standard-apartment exit with precisely the group predicate
used by the rational cuspidality statement. -/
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


include tr
variable (equiv : ∀ (g : rationalPoints G) a b r, r ∈ Set.Icc (0:ℝ) 1 →
      line (g • a) (g • b) r = g • line a b r)
    (inv : ∀ g : rationalPoints G, ∀ t ∈ R, g • t ∈ R)

include equiv inv


theorem exit (matchStart : K (T.point 0) = K x) (nonzero : T.travel ≠ 0)
    (charts : ∀ i, T.Charted C whole cont fin R i) :
    ∃ U ∈ Cover.radicals (ProperPair G), ∃ Q : Subgroup (rationalPoints G),
      ∃ route : (A.model P).Route x U Q, route.Geometry (alongSegment line) R :=
  ⟨_,proper_exit A.data nonzero,_,T.route A matchStart,
    T.verified_route A tr C whole cont fin equiv inv matchStart charts⟩

end Trip
end Slice
end CuspidalInduction.RootMotion
