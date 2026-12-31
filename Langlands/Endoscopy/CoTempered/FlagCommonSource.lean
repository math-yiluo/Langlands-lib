import Langlands.Endoscopy.CoTempered.FlagArrows

/-! # Common same-Levi input for the two paths and for reordering -/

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

/-- Ambient meromorphy and integral formulas together with the six tested
entries. The two applications use precisely this family. -/
structure CommonSource (S : Set (LeviParabolic M₀))
    (μ₀ : ∀ U W : LeviParabolic M₀, Measure (WeylQuotient U.N W.N 1))
    (R : Λ → LeviParabolic M₀ → LeviParabolic M₀ → ℂ) (κ : Λ → ℂ) where
  raw : ∀ p, SameLeviFamily M₀ (H.sourceRep p)
  mer : SameLeviFamily.MeromorphicOn C.K.toSubgroup S H.sourceRep raw
  integral : SameLeviFamily.RealizesOn S H.sourceRep μ₀ raw
  tests : H.InitialTests raw R κ
  factors : ∀ U ∈ H.visited, ∀ W ∈ H.visited, ScalarRatio (fun p => R p U W)
  sub : H.visited ⊆ S
  compact : D.g ∈ C.K
  entire : AnalyticOnNhd ℂ κ Set.univ

variable {S : Set (LeviParabolic H.diagram.P₂.D.M)}
  {μ₀ : ∀ U W : LeviParabolic H.diagram.P₂.D.M, Measure (WeylQuotient U.N W.N 1)}
  {R : Parameters X.b k → LeviParabolic H.diagram.P₂.D.M → LeviParabolic H.diagram.P₂.D.M → ℂ}
  {κ : Parameters X.b k → ℂ}

/-- The hypotheses on the initial domains and the unused pairs involve no
prior choice of a simultaneous family. -/
def commonSource (hk : D.g ∈ C.K) (sub : H.visited ⊆ S)
    (T : H.ScalarTests R κ)
    (r : ∀ U ∈ H.visited, ∀ W ∈ H.visited, ScalarRatio (fun p => R p U W))
    (hκ : AnalyticOnNhd ℂ κ Set.univ) (nz : ∃ p, κ p ≠ 0) :
    let n := H.nonvanishing T r ⟨κ,hκ,nz,fun _ => id⟩
    let E := H.arrows hk n
    (∀ i, (E i).volume = μ₀ (E i).src (E i).tgt) → InitialPair.Overlaps E →
    InitialPair.Remaining E S μ₀ → H.CommonSource S μ₀ R κ := by
  intro n E meas overlap rest
  have h := InitialPair.assemble E S μ₀ (P₂).closedLevi (fun p => ((P₂).twisted p).isSmooth)
    (fun i => (H.visited_picture _ (H.arrows_mem hk n i).1).2)
    (fun i => (H.visited_picture _ (H.arrows_mem hk n i).2).1) meas overlap rest
  exact ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1,H.initialTests hk n T h.choose_spec.2.2,
    r,sub,hk,hκ⟩

namespace CommonSource
variable {H} (Z : H.CommonSource S μ₀ R κ)

def quotients : SourceQuotients C.K.toSubgroup H.visited H.sourceRep Z.raw R :=
  ⟨fun U hU W hW => Z.mer U (Z.sub hU) W (Z.sub hW),Z.factors⟩

/-- Inversion for the first reordering on an auxiliary affine path. -/
def comparison (axis : SameLeviFamily.SourceAxisLaws C.K.toSubgroup S H.sourceRep Z.raw R) :
    (Y).reorder.change.Comparison (exponents X.b e 0) :=
  H.sourceComparison Z.quotients Z.sub axis

/-- All four normalized product witnesses with the same source laws. -/
theorem products (axis : SameLeviFamily.SourceAxisLaws C.K.toSubgroup S H.sourceRep Z.raw R) :
    OffZeros (fun p => (∀ i, (p i).re = 0) → Nonempty ((Y).upper.rectangle p).FourProducts) :=
  H.sourceProducts Z.quotients Z.sub axis (Z.tests.entries Z.compact) Z.compact Z.entire

end CommonSource
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
