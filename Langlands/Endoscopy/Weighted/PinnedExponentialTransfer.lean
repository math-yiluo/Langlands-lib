import Langlands.Endoscopy.Weighted.PinnedExponentialRow
import Langlands.Endoscopy.Weighted.PinnedShiftedDescent
import Langlands.Endoscopy.Weighted.ShiftedRowMatching

/-! # Measured transfer at a shifted exponential row -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted
open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v w' a b d s
attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace Unramified
open ActionOrbital CharZeroLocalField CentralizerArrangement.CoverCells.Heights
open CentralizerArrangement.CoverCells.Heights.Measures
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel
open DiagramUnramifiedCharts GaloisPointComparison TwistedConjugacy
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace PinnedLevi
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Q : InducedRegular.{a,b,d,0,w',0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {m : D.G ⟶ G} {V : TwistedUnit Q.R.space} {T : TwistedLeviModel B U m} {E : TwistChart U V}
  {n : ℕ} {J : Type s} {q : Q.L.rows.regular}
  (I : PinnedLevi T E) (K : PinnedField T) (S : SurvivingClasses Q q (fun _ : Fin n => J)) (y : Fin n)

open Nonstandard GeometricLie StableOrbit LocalDuality

namespace ExponentialPosition
variable {I K S y} (A : ExponentialPosition I K S y)

/-- Torus matching in the original Levi, read in the shifted chart.
The integral data are on the pinned adjoint group for this twist. -/
structure Transfer where
  T₀ : CommGroupScheme (Spec (CommRingCat.of F))
  chart : A.shift.PinnedChart T₀
  face : A.V₁.Face
  O : LocalField.TopologicalData F chart.L
  integral : LiePinnedIntegral O A.N A.H₁
  P₀ : A.shift.TorusPlacement (A.low.hom ≫ A.L.rM)
  H : GroupScheme (Spec (CommRingCat.of F))
  C₀ : GroupScheme (Spec (CommRingCat.of F))
  δ : H ⟶ D.G
  π : C₀ ⟶ H
  cover : IsSimplyConnectedDerivedCover δ π
  matching : chart.Matching P₀ cover
  roots : chart.RootConditions
  read : matching.Reading roots A.row

namespace Transfer
variable {A} (R : A.Transfer)

/-- The original group multiplier evaluated at the initial exponential
of this row, with both prescribed extension data. -/
def multiplier : ℂˣ :=
  (R.matching.pinning R.roots).multiplier (Q.L.U.target.extension R.read.o')
    (Q.L.U.source.extension R.read.o) (Q.L.q q.val)
    (Q.L.P.left (A.row.equiv A.row.initialPoint.val) A.row.η₀)

variable [Fintype J]

def matched : A.shifted.Matched where
  T₀ := R.T₀
  chart := R.chart
  face := R.face
  O := R.O
  integral := R.integral
  expansion := R.read.single.matched
  transport := R.read.single.transport
  character := R.read.single.character
  points c := R.read.single.compatible (scOrbitPoint A.row.refinement.π
    A.row.refinement.pr A.row.refinement.X c)

theorem scalar : R.matched.scalar = R.multiplier := R.read.scalar

variable (W : AmbientIntegrals T E) (hn : Q.L.NeutralConjugacy)

def presentation : TwistPresentation S y := R.matched.descent W hn

theorem base : (R.presentation W hn).B₀.κ y = R.multiplier := R.scalar

/-- In the ramified case only the neutral roots and the two torus
conditions enter the cancellation test after reading the group factor. -/
theorem transferred_zero (A₁ : ∀ y, ExponentialPosition I K S y) (R₁ : ∀ y, (A₁ y).Transfer)
    (hc : ∀ y, (A₁ y).shift.m.RationalChamber) (hs : ∀ y, (A₁ y).shift.n.UnramifiedTorus)
    (hr : ∀ y, ¬ (A₁ y).shift.m.UnramifiedTorus) (hm : ∀ y, (R₁ y).chart.target.NeutralRoots)
    (W : AmbientIntegrals T E) (hn : Q.L.NeutralConjugacy) :
    (Q.sums q).transferred = 0 :=
  ShiftedLevi.transferred_zero W hn (fun y => (A₁ y).shifted)
    (fun y => (R₁ y).matched) hc hs hr hm

set_option maxHeartbeats 4800000 in
/-- Keep all twists separate. The scale of every measured face is the
initial group multiplier divided by the number of surviving twists,
times the original face scalar. -/
theorem weighted_groups (A₁ : ∀ y, ExponentialPosition I K S y) (R₁ : ∀ y, (A₁ y).Transfer) :
    ∃ V₃ : (Σ y, ((R₁ y).presentation W hn).A.faceIndices) → LieDescentRow.{0,0,0,w',w',s} F,
      LieDescentRow.Groups V₃ (Q.transferTerm q) ∧
      ∀ y, let U₁ := (R₁ y).presentation W hn
        ∃ (Z : U₁.Z.Heights) (m₁ : ∀ c, OrbitMeasure (groupHaar U₁.D.S)
          (stabilizer (rationalPoints U₁.Cv.cover) (U₁.X₀.image c))) (N : Z.Measures U₁.X₀ m₁),
          ClassChart.NormalizedAt (B₀ := U₁.B₀) (y := y) (D := U₁.D) U₁.R m₁ ∧
          ∀ t, let L₁ := (N.family (fun _ => U₁.factor)).W t
            V₃ ⟨y,t⟩ = { L₁ with scalar := (n : ℂ)⁻¹ * ((R₁ y).multiplier : ℂ) * L₁.scalar } := by
  let U₁ := fun y => (R₁ y).presentation W hn
  choose Z m₁ N hm hJ hΔ using fun y => (U₁ y).expansion
  let C₁ := fun y => (N y).descent S (fun _ => (U₁ y).factor) (U₁ y).B₀
  let V₃ := fun y (t : (U₁ y).A.faceIndices) => (C₁ y).scaled (y,t)
  refine ⟨fun p => V₃ p.1 p.2, S.groups_sigma (Q.comparison unitEvaluation.2.2 movingOrder)
    V₃ (fun y => (C₁ y).scaled_fibres y (hJ y) (hΔ y)), ?_⟩
  intro y
  refine ⟨Z y, m₁ y, N y, hm y, ?_⟩
  intro t
  rw [← (R₁ y).base W hn]
  rfl

end Transfer
end ExponentialPosition
end PinnedLevi
end Unramified
end Langlands.Endoscopy.Weighted
