import Langlands.Endoscopy.Weighted.ShiftedLeviFactor
import Langlands.Endoscopy.Weighted.PinnedExponentialRow
import Langlands.Endoscopy.Weighted.ShiftedGroupAction

/-! # A full ambient matching for one pinned exponential position -/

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

/-- Pinning and integral data of a single twist with the matching in
the preimage of the Levi in the full derived cover. -/
structure FullTransfer where
  T₀ : CommGroupScheme (Spec (CommRingCat.of F))
  chart : A.shift.PinnedChart T₀
  face : A.V₁.Face
  O : LocalField.TopologicalData F chart.L
  integral : LiePinnedIntegral O A.N A.H₁
  roots : chart.RootConditions
  read : ShiftedClass.ExponentialRow.LeviReading chart A.row m roots

namespace FullTransfer
variable {A} (R : A.FullTransfer)

abbrev multiplier : ℂˣ := R.read.κ

variable [Fintype J]

def factor (c : A.shifted.Index) := R.chart.target.orbit.rationalFactor (A.shifted.point c)

theorem groupTerm (c : A.shifted.Index) :
    A.shifted.groupTerm c = (R.multiplier : ℂ) * R.factor c :=
  R.read.compare_source c.1 c.2

variable (W : AmbientIntegrals T E) (hn : Q.L.NeutralConjugacy)

include hn in
theorem comparison (x : J) (c : A.shifted.R.orbit x) :
    ((W.ω (S.g ⟨y,x⟩) : ℂ) * (Q.sums q).factor (S.label ⟨y,x⟩)) *
      (W.ω (A.shifted.R.transporter x c) : ℂ) = (R.multiplier : ℂ) * R.factor ⟨x,c⟩ :=
  R.read.compare W.ω W.character.restrict hn x c

/-- Leave the multiplier in the common scale of all faces of this twist. -/
def presentation : TwistPresentation S y :=
  (A.shifted.geometry W.ω R.multiplier).presentation W rfl R.factor (R.comparison W hn)

/-- Incorporate the multiplier in the coefficient at each class before
changing the Lie origin. -/
def combined : TwistPresentation S y :=
  (A.shifted.geometry W.ω 1).presentation W rfl (fun c => (R.multiplier : ℂ) * R.factor c)
    (fun x c => (R.comparison W hn x c).trans (one_mul _).symm)

/-- Both presentations use exactly the point read by the covering isomorphism. -/
theorem same_point (c : A.shifted.Index) :
    (R.presentation W hn).X₀.point c = A.action.embed (A.shifted.point c) ∧
    (R.combined W hn).X₀.point c = A.action.embed (A.shifted.point c) := ⟨rfl, rfl⟩

def coordinates : (R.presentation W hn).ShiftedCoordinates where
  M := A.M
  N := A.N
  Y := A.Y
  B := A.shift
  T₀ := R.T₀
  chart := R.chart
  V := A.V₁
  face := R.face
  H₀ := A.H₁
  O := R.O
  integral := R.integral
  action := A.action
  group := rationalPoints.mapEquiv A.action.e
  equivariant g v := by
    change A.row.refinement.S at g
    change A.row.refinement.W at v
    change Lie.targetMapLieHom A.action.e.hom F (A.row.refinement.π g • v : A.row.refinement.W) =
      rationalPoints.map A.action.e.hom g • Lie.targetMapLieHom A.action.e.hom F v
    rw [LeviDescentActual.smul_targetMapLieHom]
    exact congrArg (Lie.targetMapLieHom A.action.e.hom F) (A.row.projection.restrict g v)
  presentation := by
    have he : (fun v : A.row.refinement.W => (Lie.targetEquiv A.action.e F).symm (A.action.embed v)) =
        (fun v : A.row.refinement.W => (v : Space A.M.group)) :=
      funext fun v => (Lie.targetEquiv A.action.e F).symm_apply_apply _
    change A.shift.Presentation A.row.refinement (fun v => (Lie.targetEquiv A.action.e F).symm (A.action.embed v))
    rw [he]
    exact A.row.presentation
  factors := by
    funext c
    exact congrArg R.chart.target.orbit.rationalFactor
      ((Lie.targetEquiv A.action.e F).symm_apply_apply (A.shifted.point c)).symm

include R W hn in
theorem representatives : LieOrbitRepresentatives (rationalPoints A.M.group)
    (rationalStableOrbit (GeometricLie.extend (SeparableClosure F) A.M.group A.Y)) A.shifted.point := by
  let C := R.coordinates W hn
  have h := C.representatives
  rw [C.M.stableToralClass_eq _ C.B.origin] at h
  have he : C.point = A.shifted.point := by
    funext c
    exact (Lie.targetEquiv A.action.e F).symm_apply_apply (A.shifted.point c)
  rw [he] at h
  exact h

include W hn in
/-- Simultaneous transformation of the original weighted group term and the
Lie factor by the compact character of the shifted chart. -/
theorem permutes (z : A.N.integralPoints A.H₁) :
    ∃ e : Equiv.Perm A.shifted.Index, ∀ c,
      z.val • A.V₁.differential (A.shifted.point c) ∈
        orbit A.V₁.rationalImage (A.V₁.differential (A.shifted.point (e c))) ∧
      R.factor (e c) = (R.chart.multiplier A.V₁ R.integral z : ℂ) * R.factor c ∧
      A.shifted.groupTerm (e c) = (R.chart.multiplier A.V₁ R.integral z : ℂ) * A.shifted.groupTerm c := by
  obtain ⟨e, he⟩ := R.chart.target.permutes A.V₁ R.integral R.face A.shifted.point
    (R.representatives W hn) z
  refine ⟨e, fun c => ⟨(he c).1, (he c).2, ?_⟩⟩
  have hf : R.factor (e c) = (R.chart.multiplier A.V₁ R.integral z : ℂ) * R.factor c := (he c).2
  rw [R.groupTerm, R.groupTerm c, hf, mul_left_comm]

omit [Fintype J] in
theorem nontrivial (hc : A.shift.m.RationalChamber) (hs : A.shift.n.UnramifiedTorus)
    (hr : ¬ A.shift.m.UnramifiedTorus) (hm : R.chart.target.NeutralRoots) :
    R.chart.multiplier A.V₁ R.integral ≠ 1 :=
  R.chart.detects A.V₁ R.integral hm ((R.chart.ramified_iff R.O).mp
    ((R.chart.barredInertia_iff R.O hc hs).mpr hr))

set_option maxHeartbeats 4800000 in
theorem transferred_zero (A₁ : ∀ y, ExponentialPosition I K S y) (R₁ : ∀ y, (A₁ y).FullTransfer)
    (hc : ∀ y, (A₁ y).shift.m.RationalChamber) (hs : ∀ y, (A₁ y).shift.n.UnramifiedTorus)
    (hr : ∀ y, ¬ (A₁ y).shift.m.UnramifiedTorus) (hm : ∀ y, (R₁ y).chart.target.NeutralRoots)
    (W : AmbientIntegrals T E) (hn : Q.L.NeutralConjugacy) :
    (Q.sums q).transferred = 0 :=
  TwistPresentation.transferred_zero_of_shifted (fun y => (R₁ y).presentation W hn)
    (fun y => (R₁ y).coordinates W hn) hc hs hr hm

end FullTransfer
end ExponentialPosition
end PinnedLevi
end Unramified
end Langlands.Endoscopy.Weighted
