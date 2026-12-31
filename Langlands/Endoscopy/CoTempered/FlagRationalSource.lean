import Langlands.Endoscopy.CoTempered.FlagRemaining
import Langlands.Endoscopy.CoTempered.FlagMixedSource
import Langlands.Endoscopy.CoTempered.FlagFixed

/-! # The six integrals in the rational family of chambers -/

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
local notation "R₂" => (FlagRanks.Pair.sorted labels e pos inj).source
local notation "Z₂" => D.node hG π (R₂)
local notation "j₂" => (Z₂).l ≫ (Z₂).p
variable {m : LeviParabolic H.diagram.P₂.D.M → LeviParabolic H.diagram.P₂.D.M → ℝ≥0}
  {κ : Parameters X.b k → ℂ} {S : Set (LeviParabolic H.diagram.P₂.D.M)}

/-- Rational models for the ambient chambers and the common compact orbit
mass convention. The Levi is the embedded Levi of the original sorted flag. -/
structure RationalSystem (S : Set (LeviParabolic M₀))
    (m : LeviParabolic M₀ → LeviParabolic M₀ → ℝ≥0) : Prop where
  full : B.FullAxes
  sub : H.visited ⊆ S
  presented : ∀ U ∈ S, FlagCompact.Presented a (j₂) U
  one : ∀ U ∈ S, m U U = 1
  positive : ∀ U ∈ S, ∀ W ∈ S, U ≠ W → m U W ≠ 0

variable {H} (Z : H.RationalSystem S m)

include Z in
theorem RationalSystem.cover (U : LeviParabolic M₀) (hu : U ∈ S) : CoveredPair U U :=
  (Z.presented U hu).cover

include Z in
theorem RationalSystem.remaining {Idx : Type*} (I : Idx → InitialPair C.K.toSubgroup H.sourceRep) :
    InitialPair.RemainingAway I S (volumes C.compact m) := by
  have ad := B.admissible hG (R₂) D.δ π H.admissible
  have len := B.finiteLength hG (R₂) D.δ π H.length
  exact FlagCompact.remaining D.δ C hG B.axis D.m D.nonzero D.powers Z.full (Z₂).π ad len
    (FlagCompact.isOrderMap D.δ (Z₂).r) m I Z.presented Z.positive

variable (H)

/-- Assemble the common family from the rational flag geometry, keeping the
six calibrated mass and scalar comparisons on their original opens. -/
def rationalSource (hk : D.g ∈ C.K) (hm : H.MassTests m) (sys : H.RationalSystem S m)
    (hκ : AnalyticOnNhd ℂ κ Set.univ) (nz : ∃ x, κ x ≠ 0)
    {R : Λ → LeviParabolic M₀ → LeviParabolic M₀ → ℂ}
    (T : H.ScalarTests R κ) (r : ∀ U ∈ H.visited, ∀ W ∈ H.visited, ScalarRatio (fun p => R p U W)) :
    H.CommonSource S (volumes C.compact m) R κ :=
  H.mixedSource hk hm sys.sub sys.cover sys.one hκ nz T r (sys.remaining _)

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure
open Langlands.LocalFactor.CommonClosureWeilDeligne
open ClassicalTits ClassicalWeight ArthurNormalization
open scoped Classical
universe u₁ v₁ t₁ l
variable {p : ℕ} [Fact p.Prime] {F₀ : PadicField.{u₁} p} {E : Extension F₀}
  {Index : Type t₁} {std : Index → Parabolic (rationalPoints G)}
  {t : Kind} {n : ℕ} {B₀ : Type l} [Field B₀]
local notation "ι" => Sum (Fin X.b.val) (Fin k)
local notation "S₀" => parabolicsWithLevi std M₀

/-- Specialize the common family to the Arthur factors. The only analytic
comparisons of the six integrals required here are scalar tests. -/
def arthurRationalSource (hk : D.g ∈ C.K) (hm : H.MassTests m)
    (hc : ChamberDistance S₀ (chamberDistance std M₀))
    (C₀ : Conventions.{u₁,v₁} F₀ E) (A₀ : ClassicalTits.Frame t n B₀ (rationalPoints G))
    (L : Levi t n) (wt : ι → Lattice n) (pair : Weight n → Pair.{u₁,v₁} F₀ E)
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
    (hw : ∀ β ∈ (coroots t n).image (restrict L), β ≠ 0 → ∃ i, β (wt i) ≠ 0)
    (sys : H.RationalSystem S₀ m)
    (hκ : AnalyticOnNhd ℂ κ Set.univ) (nz : ∃ x, κ x ≠ 0) :
    let R := normalizingFactor std M₀ C₀ (frameWeightData A₀ L wt pair cont)
    H.ScalarTests R κ →
    H.CommonSource S₀ (volumes C.compact m) R κ := by
  intro R T
  exact H.rationalSource hk hm sys hκ nz T (ScalarRatio.frame hc C₀ A₀ L wt pair cont hw sys.sub)

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
