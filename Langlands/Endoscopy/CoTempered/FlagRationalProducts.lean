import Langlands.Endoscopy.CoTempered.FlagProductChart
import Langlands.Endoscopy.GenericIntertwining.PadicAdjacentAxis

/-! # Product and axis laws for the rational flag family -/

noncomputable section
open MeasureTheory Filter _root_.Topology
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining
open Langlands.Endoscopy.LocalFactor

universe u v w z
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {X : StarFactors.{z}} {k N : ℕ}
  {labels : Fin N → Coordinate X.b k} {ρ : MatrixRepresentation G (Fin N)}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] [IsAffine M.X.left]
  {D : Frame B} {hG : IsConnectedReductive G} {π : SmoothRep.{0,u,v} ℂ (rationalPoints M)}
  {C : FlagCompact G} {e : Fin k → ℝ} {pos : ∀ d, 0 < e d} {inj : Function.Injective e}
  (H : Rectangle.{u,v,w} D hG π C e pos inj)

attribute [local instance] pairMeasurable FlagSeries.affine
local notation "Y" => H.diagram
local notation "P₂" => (Y).P₂
local notation "M₀" => (P₂).D.M
local notation "Λ" => Parameters X.b k

open FlagLiftProducts
variable {m : LeviParabolic H.diagram.P₂.D.M → LeviParabolic H.diagram.P₂.D.M → ℝ≥0}
  {κ : Parameters X.b k → ℂ}

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure
open Langlands.LocalFactor.CommonClosureWeilDeligne
open ClassicalTits ClassicalWeight ArthurNormalization
open scoped Classical
universe u₁ v₁ t₁ l
variable {p : ℕ} [Fact p.Prime] {F₀ : PadicField.{u₁} p} {E : Extension F₀}
  {Index : Type t₁} {std : Index → Parabolic (rationalPoints G)}
  {t : Kind} {n : ℕ} {B₀ : Type l} [Field B₀]
local notation "S₀" => parabolicsWithLevi std M₀

local notation "d₀" => chamberDistance std M₀
local notation "vol" => volumes C.compact m

/-- Chamber and integration hypotheses for products on a rational system. -/
structure ProductGeometry (std : Index → Parabolic (rationalPoints G))
    (m : LeviParabolic M₀ → LeviParabolic M₀ → ℝ≥0)
    : Prop extends H.RationalSystem (parabolicsWithLevi std M₀) m where
  projection : ∀ i, IsClosed ((std i).P : Set (rationalPoints G)) ∧ Continuous (std i).split.projection
  finite : (parabolicsWithLevi std M₀).Finite
  chambers : ChamberDistance (parabolicsWithLevi std M₀) (chamberDistance std M₀)
  compatible : LeviParabolic.MeasuresCompatibleOn (parabolicsWithLevi std M₀)
    (chamberDistance std M₀) (volumes C.compact m)

namespace CommonSource
variable {H} (Z : H.ProductGeometry std m)
    {R : Parameters X.b k → LeviParabolic H.diagram.P₂.D.M → LeviParabolic H.diagram.P₂.D.M → ℂ}
    (J : H.CommonSource (parabolicsWithLevi std H.diagram.P₂.D.M) (volumes C.compact m) R κ)

include Z in
theorem dense (criterion : UnramifiedProductCriterionStatement.{u,v,t₁}) :
    DenseProducts S₀ d₀ H.sourceRep J.raw := by
  have hp : (P₂).D.toLevi ∈ S₀ := Z.sub (.inl rfl)
  exact DenseProducts.of_criterion criterion hp (H.visited_projection _ (.inl rfl))
    Z.projection Z.finite (P₂).A.representation (P₂).A.isSmooth (P₂).closedLevi
    H.sourceOrders H.source_twists C.compact C.K.isOpen (fun U hU => (Z.picture U hU).1)
    Z.regular Z.compatible J.mer J.integral

variable (C₀ : Conventions.{u₁,v₁} F₀ E) (A₀ : ClassicalTits.Frame t n B₀ (rationalPoints G))
  (L : Levi t n) (wt : Sum (Fin X.b.val) (Fin k) → Lattice n)
  (pair : Weight n → Pair.{u₁,v₁} F₀ E)
  (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
local notation "r₀" => normalizingFactor std M₀ C₀ (frameWeightData A₀ L wt pair cont)

include Z in
/-- The regular normalized values and all source axis laws follow from tests
on ordered adjacent pairs of the same unnormalized family. -/
theorem axisOfAdjacent (criterion : UnramifiedProductCriterionStatement.{u,v,t₁})
    (axis : PadicAdjacentAxisStatement.{u₁,v₁,u,v,0,t₁,l})
    (hw : ∀ β ∈ (coroots t n).image (restrict L), β ≠ 0 → ∃ i, β (wt i) ≠ 0)
    (J : H.CommonSource S₀ vol r₀ κ)
    (adj : SameLeviFamily.AdjacentNormalization C.K.toSubgroup S₀ d₀ H.sourceRep J.raw r₀) :
    (∀ z : Λ, (∀ i, (z i).re = 0) →
      SameLeviFamily.IsNormalizedValue C.K.toSubgroup S₀ H.sourceRep J.raw r₀ z
        (SameLeviFamily.normalizedValue C.K.toSubgroup S₀ H.sourceRep J.raw r₀ z)) ∧
    SameLeviFamily.SourceAxisLaws C.K.toSubgroup S₀ H.sourceRep J.raw r₀ := by
  exact axis std M₀ C₀ A₀ L wt pair cont C.K.toSubgroup H.sourceRep J.raw Z.chambers hw
    (fun U hU => (Z.picture U hU).1) (fun U hU => (Z.picture U hU).2) Z.finite
    (J.dense Z criterion) adj

include Z in
/-- The comparison needed for the first reordering and the four normalized
products needed for the upper rectangle, with a common choice of raw family. -/
theorem upperOfAdjacent (criterion : UnramifiedProductCriterionStatement.{u,v,t₁})
    (axis : PadicAdjacentAxisStatement.{u₁,v₁,u,v,0,t₁,l})
    (hw : ∀ β ∈ (coroots t n).image (restrict L), β ≠ 0 → ∃ i, β (wt i) ≠ 0)
    (J : H.CommonSource S₀ vol r₀ κ)
    (adj : SameLeviFamily.AdjacentNormalization C.K.toSubgroup S₀ d₀ H.sourceRep J.raw r₀) :
    Nonempty ((Y).reorder.change.Comparison (exponents X.b e 0)) ∧
    OffZeros (fun p => (∀ i, (p i).re = 0) → Nonempty ((Y).upper.rectangle p).FourProducts) := by
  have laws := (axisOfAdjacent Z C₀ A₀ L wt pair cont criterion axis hw J adj).2
  exact ⟨⟨J.comparison laws⟩,J.products laws⟩

end CommonSource
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
