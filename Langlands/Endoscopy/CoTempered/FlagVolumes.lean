import Langlands.Endoscopy.CoTempered.FlagRectangle

/-! # Agreement of the reordering measures of the two rational flags -/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Mixed

set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency.types false

namespace Series.IntegralData
universe g r
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}
  {Y Z : Series.{g,r,0} (Parameters b k) K} {T : Y.NormChart}

local instance quotientSpace (U V : Subgroup G) (g : G) :
    MeasurableSpace (WeylQuotient U V g) := borel _

/-- Changing the source norm chart leaves the Weyl quotient measure unchanged. -/
theorem sourceChart_measure (h : T = Y.normChart) (I : (Y.withChart T).IntegralData Z)
    (z : (I.sourceChart h).Ω) :
    ∃ z' : I.Ω, HEq ((I.sourceChart h).J z).measure (I.J z').measure := by
  subst T
  exact ⟨z,HEq.rfl⟩

end Series.IntegralData
end Langlands.Endoscopy.CoTempered.MainDiagram

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining

universe u
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

universe v
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {b : ℕ+} {k N : ℕ}
  {labels : Fin N → Coordinate b k} {s t : Fin N → ℤ}
  {ρ : MatrixRepresentation G (Fin N)}

open BlockOrders
universe w

open Reversal
variable {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
open OrderedSubgroupFactorization Haar QuotientIntegration

namespace FlagSeries
attribute [local instance] affine finiteType monoSplit monoFactor
  FlagCompact.quotientMeasurable FlagCompact.quotientBorel
variable {X Y : FlagSeries.{u,v} G b k} {C : FlagCompact G} {hG : IsConnectedReductive G}
  {f : X.Move Y C} (e : Fin k → ℝ) (step : DiagramStep labels e s t)
  (ha : X.π.IsAdmissible) (hl : X.π.HasFiniteLength)

attribute [local instance] Series.IntegralData.quotientSpace

def Covered (N : Subgroup (rationalPoints G)) : Prop :=
  ∀ x : N, ∃ U : OpenSubgroup N, IsCompact (U : Set N) ∧ x ∈ U

def compactVolume {P Q : Parabolic (rationalPoints G)} (w : Lift P Q)
    (C : FlagCompact G) (h : Covered P.N ∧ Covered w.pullback.N) (c : ℝ≥0) :
    Measure w.domain :=
  (flagVolume C.K C.compact P.N w.pullback.N P.closed w.pullback.closed h.1 h.2 c).map
    (StandardIntegral.chart w)

theorem compactVolume_eq {P Q P' Q' : Parabolic (rationalPoints G)} {w : Lift P Q}
    {w' : Lift P' Q'} (h : Covered P.N ∧ Covered w.pullback.N)
    (h' : Covered P'.N ∧ Covered w'.pullback.N) (c : ℝ≥0)
    (hp : P = P') (hq : Q = Q') (hw : w.rep = w'.rep) :
    HEq (compactVolume w C h c) (compactVolume w' C h' c) := by
  subst P' Q'
  have e : w = w' := by cases w; congr 1
  subst w'
  rfl

theorem OrderedEdge.covers (d : OrderedEdge hG labels f s t) :
    Covered (X.series C).D.N ∧ Covered f.change.w.pullback.N := by
  let A := (X.series C).D.N
  let B := f.change.w.pullback.N
  have h₁ := FlagCompact.radical_cover X.r
    X.r.leviSubgroup_isGeometricUnipotentRadical_radicalHom (Z := A) rfl
  have h₂ := FlagCompact.radical_cover d.data.r'
    Y.r.leviSubgroup_isGeometricUnipotentRadical_radicalHom (Z := B)
    (FlagCompact.change_radical X.r Y.r C f.g f.i f.hi X.δ Y.δ f.hδ X.π Y.π f.E)
  exact ⟨h₁, h₂⟩

/-- With the two flags fixed, varying the compact mass changes only the
scalar multiple of a fixed measure on their Weyl quotient. -/
def OrderedEdge.volume (d : OrderedEdge hG labels f s t) (c : ℝ≥0) :
    Measure f.change.w.domain := compactVolume f.change.w C d.covers c

theorem OrderedEdge.volume_eq {X' Y' : FlagSeries.{u,v} G b k} {f' : X'.Move Y' C}
    {labels' : Fin N → Coordinate b k}
    (d : OrderedEdge hG labels f s t) (d' : OrderedEdge hG labels' f' s t)
    (hp : (X.series C).D = (X'.series C).D) (hq : (Y.series C).D = (Y'.series C).D)
    (hw : f.g = f'.g) (c : ℝ≥0) : HEq (d.volume c) (d'.volume c) :=
  compactVolume_eq (C := C) (w := f.change.w) (w' := f'.change.w) d.covers d'.covers c hp hq hw

theorem OrderedEdge.measure_eq (d : OrderedEdge hG labels f s t)
    (z : (d.integral e step ha hl).Ω) :
    ((d.integral e step ha hl).J z).measure = d.volume d.data.mass := rfl

end FlagSeries

namespace FlagTorus.Frame.Rectangle
variable {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] [IsAffine M.X.left]
  {D : Frame B} {hG : IsConnectedReductive G} {π : SmoothRep.{0,u,v} ℂ (rationalPoints M)}
  {C : FlagCompact G} {e : Fin k → ℝ} {pos : ∀ d, 0 < e d} {inj : Function.Injective e}
  (H : Rectangle.{u,v,w} D hG π C e pos inj)

attribute [local instance] Series.IntegralData.quotientSpace
local notation "Q₂" => FlagRanks.Pair.sorted labels e pos inj
local notation "W₂" => D.reflect hG π (Q₂).source

private theorem stepRight :
    DiagramStep (relabel labels) e (BlockOrders.sorted (exponent labels e) (wings labels))
      (BlockOrders.middle (exponent labels e) (wings labels)) := by
  left
  have h := RegularStep.right (x := exponent (relabel labels) e) (a := wings (relabel labels))
  simpa only [exponent_eq, wings_eq, neg_neg] using h

local notation "rhs" => Frame.right C H.sorted H.middle H.reorder'
local notation "lhs" => Frame.left C H.sorted H.middle H.reorder

theorem rightMeasure (r : H.diagram.reorder'.Ω) :
    HEq (H.diagram.reorder'.J r).measure ((rhs).volume H.reorder'.mass) := by
  have ha := B.admissible hG (Q₂).source D.δ π H.admissible
  have hl := B.finiteLength hG (Q₂).source D.δ π H.length
  have ha' := ((W₂).move C).admissible ha
  have hl' := ((W₂).move C).finiteLength hl
  have h := Series.IntegralData.sourceChart_measure ((W₂).chart_eq C)
    ((rhs).integral e stepRight ha' hl') r
  exact h.elim fun r' hr => HEq.trans hr
    (heq_of_eq ((rhs).measure_eq e stepRight ha' hl' r'))

theorem leftMeasure (l : H.diagram.reorder.Ω) :
    (H.diagram.reorder.J l).measure = (lhs).volume H.reorder.mass := by
  have ha := B.admissible hG (Q₂).source D.δ π H.admissible
  have hl := B.finiteLength hG (Q₂).source D.δ π H.length
  exact (lhs).measure_eq e (.inl .left) ha hl l

set_option maxHeartbeats 300000

theorem volume_agree (c : ℝ≥0) : HEq ((rhs).volume c) ((lhs).volume c) :=
  (rhs).volume_eq (lhs) rfl rfl rfl c

/-- The two integrals may be taken at unrelated points of their respective
convergence sets. Only the compact orbit masses must coincide. -/
theorem reorderMeasures (hm : H.reorder'.mass = H.reorder.mass)
    (r : H.diagram.reorder'.Ω) (l : H.diagram.reorder.Ω) :
    HEq (H.diagram.reorder'.J r).measure (H.diagram.reorder.J l).measure := by
  have hc : (rhs).volume H.reorder'.mass = (rhs).volume H.reorder.mass :=
    congrArg (rhs).volume hm
  have t := HEq.trans (heq_of_eq hc) (H.volume_agree H.reorder.mass)
  have a := HEq.trans (H.rightMeasure r) t
  exact HEq.trans a (heq_of_eq (H.leftMeasure l).symm)

end FlagTorus.Frame.Rectangle
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
