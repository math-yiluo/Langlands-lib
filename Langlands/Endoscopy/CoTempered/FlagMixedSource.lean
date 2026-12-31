import Langlands.Endoscopy.CoTempered.FlagMassSource
import Langlands.Endoscopy.CoTempered.FlagUnion

/-! # Assembling the six integrals on the rational mixed family -/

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
local notation "P₁" => (Y).P₁
local notation "P₀" => (Y).P₀
local notation "U₂" => (P₂).translate (Y).w₂
local notation "U₁" => (Y).wP₁
local notation "a₀" => (Y).reorder.change.w
local notation "b₀" => (Y).long.change.w
local notation "c₀" => (Y).bottom.change.w
local notation "s₀" => (Y).sorted.change.w
local notation "a₁" => (Y).reorder'.change.w
local notation "l₀" => FlagLiftProducts.join (a₀) (b₀)
local notation "l₁" => FlagLiftProducts.join (s₀) (a₁)
local notation "d₀" => FlagLiftProducts.join (l₀) (c₀)
variable {m : LeviParabolic H.diagram.P₂.D.M → LeviParabolic H.diagram.P₂.D.M → ℝ≥0}
  {κ : Parameters X.b k → ℂ}

/-- The original Levi coordinates of the sorted flag, before any lift. -/
def sourceOrders : Valuations M₀ X.b k :=
  let Z := D.node hG π (FlagRanks.Pair.sorted labels e pos inj).source
  Valuations.rational Z.r Z.δ

theorem source_twists :
    H.sourceRep = unramifiedTwist (P₂).A.representation H.sourceOrders.H H.sourceOrders.q :=
  rfl

theorem visited_projection (Q : LeviParabolic M₀) (hQ : Q ∈ H.visited) :
    IsClosed (Q.P : Set (rationalPoints G)) ∧ Continuous Q.split.projection := by
  rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(P₂).closed,(P₂).projection⟩
  · exact ⟨((P₂).atLift (P₁) (a₀)).closed,((P₂).atLift (P₁) (a₀)).projection⟩
  · exact ⟨((P₂).atLift (P₀) (l₀)).closed,((P₂).atLift (P₀) (l₀)).projection⟩
  · exact ⟨((P₂).atLift (U₂) (s₀)).closed,((P₂).atLift (U₂) (s₀)).projection⟩
  · exact ⟨((P₂).atLift (U₁) (l₁)).closed,((P₂).atLift (U₁) (l₁)).projection⟩
  · exact ⟨((P₂).atLift (Y).wP₀ (d₀)).closed,((P₂).atLift (Y).wP₀ (d₀)).projection⟩

variable {S : Set (LeviParabolic H.diagram.P₂.D.M)}
  {R : Parameters X.b k → LeviParabolic H.diagram.P₂.D.M → LeviParabolic H.diagram.P₂.D.M → ℂ}

/-- Only unlisted off-diagonal pairs need additional continuations. The
six initial domains may be disjoint even for repeated ordered pairs. -/
def mixedSource (hk : D.g ∈ C.K) (hm : H.MassTests m)
    (sub : H.visited ⊆ S) (cov : ∀ U ∈ S, CoveredPair U U) (one : ∀ U ∈ S, m U U = 1)
    (hκ : AnalyticOnNhd ℂ κ Set.univ) (nz : ∃ x, κ x ≠ 0)
    (T : H.ScalarTests R κ) (r : ∀ U ∈ H.visited, ∀ W ∈ H.visited, ScalarRatio (fun p => R p U W)) :
    let a := H.nonvanishing T r ⟨κ,hκ,nz,fun _ => id⟩
    InitialPair.RemainingAway (H.arrows hk a) S (volumes C.compact m) →
      H.CommonSource S (volumes C.compact m) R κ := by
  intro a rest
  have h := InitialPair.assembleTwists (H.arrows hk a) S (volumes C.compact m)
    H.sourceOrders (P₂).A.representation H.source_twists (P₂).A.isSmooth
    (P₂).closedLevi C.K.isOpen C.compact
    (fun i => H.visited_projection _ (H.arrows_mem hk a i).1)
    (fun i => (H.visited_picture _ (H.arrows_mem hk a i).1).1)
    (fun i => (H.visited_picture _ (H.arrows_mem hk a i).2).1)
    (H.arrows_volume hk a hm) (fun x => ((P₂).twisted x).isSmooth)
    (fun i => (H.visited_picture _ (H.arrows_mem hk a i).1).2)
    (fun i => sub (H.arrows_mem hk a i).1)
    (fun U hU => FlagLiftProducts.diagonal C.compact m U (cov U hU) (one U hU)) rest
  exact ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1,H.initialTests hk a T h.choose_spec.2.2,
    r,sub,hk,hκ⟩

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

/-- Use the Arthur normalizing factors on the common ambient chamber system.
Repeated initial domains need no compatibility test. -/
def arthurMixedSource (hk : D.g ∈ C.K) (hm : H.MassTests m)
    (hc : ChamberDistance S₀ (chamberDistance std M₀))
    (C₀ : Conventions.{u₁,v₁} F₀ E) (A₀ : ClassicalTits.Frame t n B₀ (rationalPoints G))
    (L : Levi t n) (wt : ι → Lattice n) (pair : Weight n → Pair.{u₁,v₁} F₀ E)
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
    (hw : ∀ β ∈ (coroots t n).image (restrict L), β ≠ 0 → ∃ i, β (wt i) ≠ 0)
    (sub : H.visited ⊆ S₀) (cov : ∀ U ∈ S₀, CoveredPair U U) (one : ∀ U ∈ S₀, m U U = 1)
    (hκ : AnalyticOnNhd ℂ κ Set.univ) (nz : ∃ x, κ x ≠ 0) :
    let R := normalizingFactor std M₀ C₀ (frameWeightData A₀ L wt pair cont)
    ∀ T : H.ScalarTests R κ,
    let r := ScalarRatio.frame hc C₀ A₀ L wt pair cont hw sub
    let a := H.nonvanishing T r ⟨κ,hκ,nz,fun _ => id⟩
    let I := H.arrows hk a
    InitialPair.RemainingAway I S₀ (volumes C.compact m) →
      H.CommonSource S₀ (volumes C.compact m) R κ := by
  intro R T r a I rest
  exact H.mixedSource hk hm sub cov one hκ nz T r rest

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
