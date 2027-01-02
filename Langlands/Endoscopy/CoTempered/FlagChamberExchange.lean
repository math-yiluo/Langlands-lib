import Langlands.Endoscopy.CoTempered.FlagPairedRays
import Langlands.Endoscopy.CoTempered.FlagWallExchange
import Langlands.Endoscopy.CoTempered.FlagRationalWalls

/-! # Rational chambers with measured exchanges and local scalar returns -/

noncomputable section
open MeasureTheory Filter _root_.Topology
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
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

namespace FlagTorus.Frame.Rectangle
variable {X : StarFactors.{z}} {k N : ℕ}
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

local notation "R₂" => (FlagRanks.Pair.sorted labels e pos inj).source
local notation "Z₂" => D.node hG π (R₂)
local notation "j₂" => (Z₂).l ≫ (Z₂).p

/-- Geometric inputs for each ordered pair of neighboring chambers. -/
structure WallGeometry (std : Index → Parabolic (rationalPoints G))
    (m : LeviParabolic M₀ → LeviParabolic M₀ → ℝ≥0) : Prop where
  form : ∀ U ∈ parabolicsWithLevi std M₀, ∀ W ∈ parabolicsWithLevi std M₀,
    chamberDistance std M₀ U W = 1 → FlagCompact.CommonForm a (j₂) hG U W
  exchange : ∀ U ∈ parabolicsWithLevi std M₀, ∀ W ∈ parabolicsWithLevi std M₀,
    chamberDistance std M₀ U W = 1 →
    ExchangeVolumes C.K.toSubgroup U W (volumes C.compact m U W) (volumes C.compact m W U)

namespace RationalChambers
variable {H} (Z : H.RationalChambers std m)

include Z in
private theorem mass_ne {U W : LeviParabolic M₀} (hu : U ∈ S₀) (hw : W ∈ S₀) :
    m U W ≠ 0 := by
  by_cases h : U = W
  · subst W
    rw [Z.one U hu]
    exact one_ne_zero
  exact Z.positive U hu W hw h

include Z in
/-- Recover the reflected integral tests from the two rational presentations.
The local return calculation can use independent integral regions. -/
theorem wallTests {R : Λ → LeviParabolic M₀ → LeviParabolic M₀ → ℂ}
    (geo : H.WallGeometry std m)
    (returns : ∀ U ∈ S₀, ∀ W ∈ S₀, d₀ U W = 1 →
      Nonempty (WallReturn C.K.toSubgroup U W H.sourceRep vol R)) :
    WallTests std C.K.toSubgroup H.sourceRep vol R := by
  intro U hu W hw hd
  have ad := B.admissible hG (R₂) D.δ π H.admissible
  have len := B.finiteLength hG (R₂) D.δ π H.length
  obtain ⟨x,hf,hg⟩ := FlagCompact.pairedRays hG D.δ C (Z₂).π ad len
    (FlagCompact.isOrderMap D.δ (Z₂).r) m B.axis D.m D.nonzero D.powers Z.full
    (geo.form U hu W hw hd) (Z.mass_ne hu hw) (Z.mass_ne hw hu)
  obtain ⟨T⟩ := returns U hu W hw hd
  exact T.wallEntry H.sourceOrders (P₂).A.representation H.source_twists
    (P₂).A.isSmooth (P₂).closedLevi (Z.height U hu) (Z.height W hw)
    (geo.exchange U hu W hw hd) (fun n => n • x) hf hg

variable (C₀ : Conventions.{u₁,v₁} F₀ E) (A₀ : ClassicalTits.Frame t n B₀ (rationalPoints G))
  (L : Levi t n) (wt : Sum (Fin X.b.val) (Fin k) → Lattice n)
  (pair : Weight n → Pair.{u₁,v₁} F₀ E)
  (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
local notation "r₀" => normalizingFactor std M₀ C₀ (frameWeightData A₀ L wt pair cont)

include Z in
/-- The comparison and upper products from geometric exchanges and
local scalar calculations on the adjacent pairs. -/
theorem upperFromReturns (criterion : UnramifiedProductCriterionStatement.{u,v,t₁})
    (axis : PadicAdjacentAxisStatement.{u₁,v₁,u,v,0,t₁,l})
    (regularity : PadicAdjacentRegularityStatement.{u₁,v₁,u,v,0,t₁,l,max u v,max u v})
    (central : PadicCentralWallsStatement.{u,0,t₁,l})
    (form : InvariantPositiveForm (P₂).A.representation)
    (hw : ∀ β ∈ (coroots t n).image (restrict L), β ≠ 0 → ∃ i, β (wt i) ≠ 0)
    (reflection : ReflectedBlockPairs C₀ L pair cont)
    (hop : ∀ P ∈ S₀, ∀ Q ∈ S₀, ∀ T, separatingLevis std M₀ P Q = {T} →
      ∀ β, β ∈ leviWeights A₀ L T (P.P ⊓ T) ↔ -β ∈ leviWeights A₀ L T (Q.P ⊓ T))
    (center : ∀ i, wt i ∈ L.splitCenter)
    (walls : Nontrivial (Sum (Fin X.b.val) (Fin k)) → CentralWalls std M₀ H.sourceOrders.H A₀ L wt)
    (geo : H.WallGeometry std m)
    (returns : ∀ U ∈ S₀, ∀ W ∈ S₀, d₀ U W = 1 →
      Nonempty (WallReturn C.K.toSubgroup U W H.sourceRep vol r₀))
    (hk : D.g ∈ C.K) (hm : H.MassTests m) (hκ : AnalyticOnNhd ℂ κ Set.univ)
    (nz : ∃ x, κ x ≠ 0) (T : H.ScalarTests r₀ κ) :
    Nonempty ((Y).reorder.change.Comparison (exponents X.b e 0)) ∧
    OffZeros (fun p => (∀ i, (p i).re = 0) → Nonempty ((Y).upper.rectangle p).FourProducts) := by
  exact Z.upperFromWalls C₀ A₀ L wt pair cont criterion axis regularity central form hw
    reflection hop center walls (Z.wallTests geo returns) hk hm hκ nz T

end RationalChambers
end FlagTorus.Frame.Rectangle
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
