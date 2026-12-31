import Langlands.Endoscopy.CoTempered.FlagPathVolume

/-! # The measures and scalar functions of all six rational flag integrals -/

noncomputable section
open MeasureTheory Filter _root_.Topology
open scoped NNReal
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Series.IntegralData
open GenericIntertwining Mixed FlagLiftProducts
attribute [local instance] domainMeasurable domainBorel

universe g r
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}
  {A B : Series.{g,r,0} (Parameters b k) K}

/-- The volume is fixed over the entire initial set. The scalar is read on
the common parameters, independently of the character chart. -/
structure Calibrated (I : A.IntegralData B) (m : ℝ≥0) (f : Parameters b k → ℂ) : Prop where
  covers : CoveredPair A.D.toLevi I.change.w.pullback
  measure : ∀ z, (I.J z).measure = arrowVolume A.compact I.change.w covers m
  scalar : ∀ p (h : A.χ p ∈ I.Ω), I.scalar ⟨_, h⟩ = f p

namespace Calibrated
variable {m : ℝ≥0} {f : Parameters b k → ℂ} {T : B.NormChart}

theorem target (h : T = B.normChart) {I : A.IntegralData (B.withChart T)}
    (H : I.Calibrated m f) : (I.targetChart h).Calibrated m f := by
  subst T
  exact H

theorem source (h : T = B.normChart) {I : (B.withChart T).IntegralData A}
    (H : I.Calibrated m f) : (I.sourceChart h).Calibrated m f := by
  subst T
  exact H

variable {I : A.IntegralData B} (H : I.Calibrated m f) {D : Parabolic G}
local notation "w₀" => I.change.w
local notation "Λ" => Parameters b k

/-- The two remaining tests in the original coordinates of the path. -/
def Initial {M : Subgroup G} (P Q : LeviParabolic M) (h : CoveredPair P Q)
    {π : Λ → Representation ℂ M A.A} (J : ∀ p, SameLeviFamily M (π p))
    (R : Λ → LeviParabolic M → LeviParabolic M → ℂ) (κ : Λ → ℂ) : Prop :=
  ∀ᶠ p in 𝓝 I.x,
    P.Realizes Q (π p) (pairVolume A.compact P Q h m) (J p P Q) ∧
    f p = κ p * (R p P Q)⁻¹

abbrev FirstTest (J : ∀ p, SameLeviFamily A.D.M (A.mixedRep p))
    (R : Λ → LeviParabolic A.D.M → LeviParabolic A.D.M → ℂ) (κ : Λ → ℂ) : Prop :=
  Initial (I := I) (m := m) (f := f) A.D.toLevi (w₀).pullback H.covers J R κ

abbrev LaterTest (a : Lift D A.D) {π : Λ → Representation ℂ D.M A.A}
    (J : ∀ p, SameLeviFamily D.M (π p))
    (R : Λ → LeviParabolic D.M → LeviParabolic D.M → ℂ) (κ : Λ → ℂ) : Prop :=
  Initial (I := I) (m := m) (f := f) a.pullback (FlagLiftProducts.join a (w₀)).pullback
    (coveredAlong a (w₀) H.covers) J R κ

def first (J : ∀ p, SameLeviFamily A.D.M (A.mixedRep p))
    (R : Λ → LeviParabolic A.D.M → LeviParabolic A.D.M → ℂ) (κ : Λ → ℂ)
    (h : H.FirstTest J R κ) :
    I.Entry (fun p => (J p).normalize (R p)) κ := by
  refine I.entryAtSource J R κ (pairVolume A.compact A.D.toLevi (w₀).pullback H.covers m) (h.mono fun _ hp => hp.1) ?_
  filter_upwards [h] with p hp
  intro hz
  exact ⟨(H.measure _).trans (firstVolume A.compact (w₀) H.covers m).symm,
    (H.scalar p hz).trans hp.2⟩

def later (a : Lift D A.D) (hk : a.rep ∈ K) {π : Λ → Representation ℂ D.M A.A}
    (ha : ∀ p, A.mixedRep p = a.act (π p))
    (J : ∀ p, SameLeviFamily D.M (π p))
    (R : Λ → LeviParabolic D.M → LeviParabolic D.M → ℂ) (κ : Λ → ℂ)
    (h : H.LaterTest a J R κ) :
    I.Entry (FlagLiftProducts.along a ha (fun p => (J p).normalize (R p))) κ := by
  refine I.entryAtStep a ha J R κ
    (pairVolume A.compact a.pullback (FlagLiftProducts.join a (w₀)).pullback
      (coveredAlong a (w₀) H.covers) m) (h.mono fun _ hp => hp.1) ?_
  filter_upwards [h] with p hp
  intro hz
  exact ⟨(H.measure _).trans (laterVolume A.compact a (w₀) hk H.covers m).symm,
    (H.scalar p hz).trans hp.2⟩

end Calibrated
end Langlands.Endoscopy.CoTempered.MainDiagram.Series.IntegralData

namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.IntegralDiagram
open GenericIntertwining
universe g r
variable {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}
  {P₂ P₁ P₀ wP₁ wP₀ : Series.{g,r,0} (Parameters b k) K}
  {w₂ : Lift P₂.D P₂.D} {T : (P₂.translate w₂).NormChart}
  (h : T = (P₂.translate w₂).normChart)
  (reorder : P₂.IntegralData P₁) (long : P₁.IntegralData P₀) (bottom : P₀.IntegralData wP₀)
  (sorted : P₂.IntegralData ((P₂.translate w₂).withChart T))
  (top : sorted.change.w = w₂) (topId : ∀ p (v : P₂.A), sorted.change.identify p v = v)
  (reorder' : ((P₂.translate w₂).withChart T).IntegralData wP₁)
  (long' : wP₁.IntegralData wP₀) (adm : P₂.A.IsAdmissible)

private theorem ofChart_calibrated (D : IntegralDiagram.{g,r} b k K)
    (eq : D = ofChart h reorder long bottom sorted top topId reorder' long' adm)
    {m₁ m₂ m₃ m₄ m₅ m₆ : ℝ≥0} {f₁ f₂ f₃ f₄ f₅ f₆ : Parameters b k → ℂ}
    (p₁ : reorder.Calibrated m₁ f₁) (p₂ : long.Calibrated m₂ f₂)
    (p₃ : bottom.Calibrated m₃ f₃) (p₄ : sorted.Calibrated m₄ f₄)
    (p₅ : reorder'.Calibrated m₅ f₅) (p₆ : long'.Calibrated m₆ f₆) :
    D.reorder.Calibrated m₁ f₁ ∧ D.long.Calibrated m₂ f₂ ∧ D.bottom.Calibrated m₃ f₃ ∧
    D.sorted.Calibrated m₄ f₄ ∧ D.reorder'.Calibrated m₅ f₅ ∧ D.long'.Calibrated m₆ f₆ := by
  subst D
  exact ⟨p₁, p₂, p₃, p₄.target h, p₅.source h, p₆⟩

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.IntegralDiagram

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining
open FlagLiftProducts BlockOrders

universe u v w
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 3600000

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean domainMeasurable domainBorel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {b : ℕ+} {k N : ℕ}
  {labels : Fin N → Coordinate b k} {s t : Fin N → ℤ}
  {ρ : MatrixRepresentation G (Fin N)}
  {C : FlagCompact G} {hG : IsConnectedReductive G}

namespace FlagSeries
variable {X Y : FlagSeries.{u,v} G b k} {f : X.Move Y C}

def Scale.ratio (d : Scale X C) (p : Parameters b k) : ℂ :=
  d.num.val ((X.series C).χ p) / d.den.val ((X.series C).χ p)

theorem OrderedEdge.calibrated (d : OrderedEdge hG labels f s t) (e : Fin k → ℝ)
    (step : DiagramStep labels e s t) (ha : X.π.IsAdmissible) (hl : X.π.HasFiniteLength) :
    (d.integral e step ha hl).Calibrated d.data.mass
      (fun p => d.data.num.val ((X.series C).χ p) / d.data.den.val ((X.series C).χ p)) :=
  ⟨d.covers, fun z => d.measure_eq e step ha hl z, fun _ _ => rfl⟩

end FlagSeries

namespace FlagTorus.Frame.Rectangle
variable {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] [IsAffine M.X.left]
  {D : Frame B} {π : SmoothRep.{0,u,v} ℂ (rationalPoints M)}
  {e : Fin k → ℝ} {pos : ∀ d, 0 < e d} {inj : Function.Injective e}
  (H : Rectangle.{u,v,w} D hG π C e pos inj)

open private right_step long_step from Langlands.Endoscopy.CoTempered.FlagRectangle
local notation "Q₂" => FlagRanks.Pair.sorted labels e pos inj
local notation "Q₁" => FlagRanks.Pair.middle labels e pos inj
local notation "Q₀" => FlagRanks.Pair.bottom labels e pos inj
local notation "W₂" => D.reflect hG π (Q₂).source

structure SixMeasures : Prop where
  reorder : H.diagram.reorder.Calibrated H.reorder.mass H.reorder.ratio
  long : H.diagram.long.Calibrated H.long.mass H.long.ratio
  bottom : H.diagram.bottom.Calibrated H.base.mass H.base.ratio
  sorted : H.diagram.sorted.Calibrated H.top.mass H.top.ratio
  reorder' : H.diagram.reorder'.Calibrated H.reorder'.mass H.reorder'.ratio
  long' : H.diagram.long'.Calibrated H.long'.mass H.long'.ratio

local notation "L₂" => D.node hG π (Q₂).source
local notation "L₁" => D.node hG π (Q₁).source
local notation "L₀" => D.node hG π (Q₀).source
local notation "R₂" => D.other hG π C (Q₂).source
local notation "R₁" => D.other hG π C (Q₁).source
local notation "R₀" => D.other hG π C (Q₀).source
/-- All six calibrations follow from the ordered flag construction, including
the two character charts at the upper right vertex. -/
theorem sixMeasures : H.SixMeasures := by
  have a₂ := B.admissible hG (Q₂).source D.δ π H.admissible
  have l₂ := B.finiteLength hG (Q₂).source D.δ π H.length
  have a₁ := B.admissible hG (Q₁).source D.δ π H.admissible
  have l₁ := B.finiteLength hG (Q₁).source D.δ π H.length
  have a₀' := B.admissible hG (Q₀).source D.δ π H.admissible
  have l₀' := B.finiteLength hG (Q₀).source D.δ π H.length
  let r := (D.reflect hG π (Q₁).source).move C
  obtain ⟨p₁,p₂,p₃,p₄,p₅,p₆⟩ := IntegralDiagram.ofChart_calibrated (P₂ := (L₂).series C)
    (w₂ := (L₂).lift (L₂) C D.g D.i (W₂).hi) (T := (W₂).chart C)
    (P₁ := (L₁).series C) (P₀ := (L₀).series C) (wP₁ := (R₁).series C) (wP₀ := (R₀).series C)
    ((W₂).chart_eq C)
    ((Frame.left C H.sorted H.middle H.reorder).integral e (.inl .left) a₂ l₂)
    ((Frame.left C H.middle H.bottom H.long).integral e (.inl .long) a₁ l₁)
    ((across C (Q₀) H.bottom H.base).integral e (.inr ⟨rfl,rfl⟩) a₀' l₀')
    ((across C (Q₂) H.sorted H.top).integral e (.inl .top) a₂ l₂) rfl (fun _ _ => rfl)
    ((Frame.right C H.sorted H.middle H.reorder').integral e right_step
      (((W₂).move C).admissible a₂) (((W₂).move C).finiteLength l₂))
    ((Frame.right C H.middle H.bottom H.long').integral e long_step
      (r.admissible a₁) (r.finiteLength l₁)) a₂ H.diagram rfl
    ((Frame.left C H.sorted H.middle H.reorder).calibrated e (.inl .left) a₂ l₂)
    ((Frame.left C H.middle H.bottom H.long).calibrated e (.inl .long) a₁ l₁)
    ((across C (Q₀) H.bottom H.base).calibrated e (.inr ⟨rfl,rfl⟩) a₀' l₀')
    ((across C (Q₂) H.sorted H.top).calibrated e (.inl .top) a₂ l₂)
    ((Frame.right C H.sorted H.middle H.reorder').calibrated e right_step
      (((W₂).move C).admissible a₂) (((W₂).move C).finiteLength l₂))
    ((Frame.right C H.middle H.bottom H.long').calibrated e long_step
      (r.admissible a₁) (r.finiteLength l₁))
  exact ⟨p₁,p₂,p₃,p₄,p₅,p₆⟩

end FlagTorus.Frame.Rectangle
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
