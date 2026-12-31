import Langlands.Endoscopy.CoTempered.FlagCommonSource
import Langlands.Endoscopy.CoTempered.FlagDiagonal
import Langlands.Endoscopy.CoTempered.FlagRatios

/-! # A common source with prescribed orbit masses and Arthur factors -/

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

attribute [local instance] pairMeasurable
local notation "Y" => H.diagram
local notation "P₂" => (Y).P₂
local notation "M₀" => (P₂).D.M
local notation "Λ" => Parameters X.b k

open FlagLiftProducts
local notation "a₀" => (Y).reorder.change.w
local notation "b₀" => (Y).long.change.w
local notation "c₀" => (Y).bottom.change.w
local notation "s₀" => (Y).sorted.change.w
local notation "a₁" => (Y).reorder'.change.w
local notation "b₁" => (Y).long'.change.w
local notation "l₀" => FlagLiftProducts.join (a₀) (b₀)
local notation "l₁" => FlagLiftProducts.join (s₀) (a₁)
local notation "d₀" => FlagLiftProducts.join (l₀) (c₀)
local notation "d₁" => FlagLiftProducts.join (l₁) (b₁)
local notation "P" => (P₂).D.toLevi

/-- Matching of the six compact orbit masses after returning to the original Levi. -/
structure MassTests (m : LeviParabolic M₀ → LeviParabolic M₀ → ℝ≥0) : Prop where
  a : H.reorder.mass = m P (a₀).pullback
  b : H.long.mass = m (a₀).pullback (l₀).pullback
  c : H.base.mass = m (l₀).pullback (d₀).pullback
  s : H.top.mass = m P (s₀).pullback
  a' : H.reorder'.mass = m (s₀).pullback (l₁).pullback
  b' : H.long'.mass = m (l₁).pullback (d₁).pullback

variable {m : LeviParabolic H.diagram.P₂.D.M → LeviParabolic H.diagram.P₂.D.M → ℝ≥0}
  {κ : Parameters X.b k → ℂ}

set_option maxHeartbeats 5600000 in
/-- Agreement on the orbit masses suffices for agreement on the full measures. -/
theorem arrows_volume (hk : D.g ∈ C.K) (n : H.Nonvanishing) (hm : H.MassTests m) (i : Fin 6) :
    (H.arrows hk n i).volume =
      volumes C.compact m (H.arrows hk n i).src (H.arrows hk n i).tgt := by
  have step {U W : LeviParabolic M₀} (h : CoveredPair U W) {c : ℝ≥0} (hc : c = m U W) :
      pairVolume C.compact U W h c = volumes C.compact m U W := by
    rw [hc,volumes_eq C.compact m h]
  fin_cases i
  · exact step H.sixMeasures.reorder.covers hm.a
  · exact step (coveredAlong (a₀) (b₀) H.sixMeasures.long.covers) hm.b
  · exact step (coveredAlong (l₀) (c₀) H.sixMeasures.bottom.covers) hm.c
  · exact step H.sixMeasures.sorted.covers hm.s
  · exact step (coveredAlong (s₀) (a₁) H.sixMeasures.reorder'.covers) hm.a'
  · exact step (coveredAlong (l₁) (b₁) H.sixMeasures.long'.covers) hm.b'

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
The unlisted continuation tests and the overlap tests both omit the diagonal. -/
def arthurSource (hk : D.g ∈ C.K) (hm : H.MassTests m)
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
    InitialPair.OverlapsAway I → InitialPair.RemainingAway I S₀ (volumes C.compact m) →
      H.CommonSource S₀ (volumes C.compact m) R κ := by
  intro R T r a I overlap rest
  have h := InitialPair.assembleAway I S₀ (volumes C.compact m) (P₂).closedLevi
    (fun x => ((P₂).twisted x).isSmooth)
    (fun i => (H.visited_picture _ (H.arrows_mem hk a i).1).2)
    (fun i => (H.visited_picture _ (H.arrows_mem hk a i).2).1)
    (fun i => sub (H.arrows_mem hk a i).1) (H.arrows_volume hk a hm)
    (fun U hU => FlagLiftProducts.diagonal C.compact m U (cov U hU) (one U hU)) overlap rest
  exact ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1,H.initialTests hk a T h.choose_spec.2.2,
    r,sub,hk,hκ⟩

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
