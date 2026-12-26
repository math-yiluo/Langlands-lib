import Langlands.Endoscopy.Weighted.TwistRamifiedAction
import Langlands.Endoscopy.Weighted.DiagramTorusInertia
import Langlands.Endoscopy.Weighted.DiagramInducedInertia

/-! # Changes of variables from shifted classes on individual twists -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v w w' k a b d s u l z a' b' i' j' k'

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

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

variable {n : ℕ} {J : Fin n → Type s} {Q : InducedRegular.{a,b,d,0,w',0} F}
  {q : Q.L.rows.regular}

open Nonstandard GeometricLie StableOrbit LocalDuality GaloisPointComparison TwistedConjugacy
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace TwistPresentation
variable {S : SurvivingClasses Q q J} {y : Fin n} (T : TwistPresentation.{v,w,w',k,a,b,d,s} S y)

omit [CharZero F] in
/-- Nonvanishing survives the comparison at every refined class. -/
theorem factor_ne (c : T.X₀.I) : T.factor c ≠ 0 := by
  obtain ⟨⟨x, u⟩, rfl⟩ := (T.B₀.index y).surjective c
  intro he
  have h := T.comparison x u
  rw [he, mul_zero] at h
  exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) ((Q.sums q).factor_ne _)) (Units.ne_zero _) h

/-- A shifted diagram and its refinement at this twist. Only the lift
from the shifted class is required of the class projection. -/
structure ShiftedCoordinates where
  M : DiagramPinned F (SeparableClosure F)
  N : DiagramPinned F (SeparableClosure F)
  [affM : IsAffine M.group.X.left]
  [affN : IsAffine N.group.X.left]
  Y : Space M.group
  B : ShiftedClass M Y
  T₀ : CommGroupScheme (Spec (CommRingCat.of F))
  chart : B.PinnedChart T₀
  V : LiePinnedCover M N
  face : V.Face
  H₀ : LocalFieldIntegralModel F N.group
  O : LocalField.TopologicalData F chart.L
  integral : LiePinnedIntegral O N H₀
  action : PinnedCoverAction T.D V H₀
  group : (T.B₀.R y).S ≃* rationalPoints T.Cv.leviSc
  equivariant : ∀ g : (T.B₀.R y).S, ∀ v, T.B₀.incl y ((T.B₀.R y).π g • v) = group g • T.B₀.incl y v
  presentation : B.Presentation (T.B₀.R y)
    (fun z => (Lie.targetEquiv action.e F).symm (T.B₀.incl y z))
  factors : T.factor = fun c => chart.target.orbit.rationalFactor
    ((Lie.targetEquiv action.e F).symm (T.X₀.point c))

namespace ShiftedCoordinates
attribute [instance] affM affN
variable {T} (D : T.ShiftedCoordinates)

def point (c : T.X₀.I) := (Lie.targetEquiv D.action.e F).symm (T.X₀.point c)

theorem points (c : T.X₀.I) : T.X₀.point c = D.action.embed (D.point c) :=
  ((Lie.targetEquiv D.action.e F).apply_symm_apply _).symm

/-- The group coefficients give membership, the central shift gives
coverage, and the refinement by rational orbits gives separation. -/
theorem representatives : LieOrbitRepresentatives (rationalPoints D.M.group)
    (stableToralClass D.M.pin (D.B.I.point (D.B.L.barredPoint D.B.u D.B.v))) D.point := by
  let v := (Lie.targetEquiv D.action.e F).symm.toEmbedding
  have hp := (T.B₀.R y).representatives (D.group.trans (rationalPoints.mapEquiv D.action.e.symm))
    ((T.B₀.incl y).trans v) (by
      intro g z
      change Lie.targetMapLieHom D.action.e.inv F (T.B₀.incl y ((T.B₀.R y).π g • z)) =
        rationalPoints.map D.action.e.inv (D.group g) • Lie.targetMapLieHom D.action.e.inv F (T.B₀.incl y z)
      rw [D.equivariant, LeviDescentActual.smul_targetMapLieHom])
    (T.B₀.index y) D.point (fun c => congrArg v (T.B₀.point y c))
  refine ⟨?_, ?_, hp.separates⟩
  · intro c
    apply (D.chart.support _).mp
    have h := T.factor_ne c
    rw [D.factors] at h
    exact h
  · intro Y hY
    rw [D.M.stableToralClass_eq _ D.B.origin] at hY
    obtain ⟨z, hz, rfl⟩ := D.presentation.lift D.B Y hY
    exact hp.covers _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩

/-- With the full first root description one obtains all the data of
the direct inertia criterion. -/
def ramifiedData (hc : D.B.m.RationalChamber) (hs : D.B.n.UnramifiedTorus)
    (hr : ¬ D.B.m.UnramifiedTorus)
    (hf : HasDiagramFirstRoots D.B.I.lattice (D.chart.R.point D.chart.m.ε) D.chart.q.s) :
    T.RamifiedData where
  M := D.M
  N := D.N
  Y := D.Y
  T₀ := D.T₀
  Δ := D.chart.target
  V := D.V
  face := D.face
  H₀ := D.H₀
  O := D.O
  integral := D.integral
  action := D.action
  p := D.point
  points := D.points
  origin := D.chart.origin
  representatives := by rw [← D.chart.point]; exact D.representatives
  factors := D.factors
  first := hf
  inertia := (D.chart.barredInertia_iff D.O hc hs).mpr hr

/-- Apply a transformation criterion on the shifted class directly to
the measured rows of the twist. -/
theorem ramified_of_transformation
    (h : HasRamifiedLieTransformation.{0,0,w',w',k} D.V D.H₀ D.Y
      (stableToralClass D.M.pin (D.B.I.point (D.B.L.barredPoint D.B.u D.B.v)))
      D.chart.target.orbit.rationalFactor) : T.Ramified := by
  obtain ⟨χ, hχ, _, _, hcan⟩ := h
  obtain ⟨g, hg⟩ := DFunLike.ne_iff.mp hχ
  intro W m N hn t
  let R := (N.family (fun _ => T.factor)).W t
  let f : R.D.L → Space D.M.group := Function.extend (T.Z.cell t).lieEmbedding
    (Lie.targetEquiv D.action.e F).symm (fun _ => 0)
  have hp (c : T.X₀.I) : f (R.D.point c) = D.point c :=
    (T.Z.cell t).lieEmbedding.injective.extend_apply _ (fun _ => 0) (T.X₀.point c)
  have he : R = LieDescentRow.mk R.D R.m
      (fun c => D.chart.target.orbit.rationalFactor (f (R.D.point c))) R.scalar := by
    have hf : R.factor = fun c => D.chart.target.orbit.rationalFactor (f (R.D.point c)) := by
      change T.factor = _
      rw [D.factors]
      exact funext fun c => congrArg _ (hp c).symm
    rw [← hf]
  change R.Cancels
  rw [he]
  refine hcan D.B.origin R.D R.m f R.scalar ?_ g hg ?_
  · rw [show (fun c => f (R.D.point c)) = D.point from funext hp]
    exact D.representatives
  · intro c c'
    rw [hp, hp]
    exact fun h => D.action.transport D.point D.points N D.face (hn.motionInvariant T.volume T.Z)
      g c c' h t

/-- The neutral roots of the covering Levi suffice for the ramified case. -/
theorem ramified (hc : D.B.m.RationalChamber) (hs : D.B.n.UnramifiedTorus)
    (hr : ¬ D.B.m.UnramifiedTorus) (hm : D.chart.target.NeutralRoots) : T.Ramified := by
  have hn := (D.chart.barredInertia_iff D.O hc hs).mpr hr
  exact D.ramified_of_transformation (D.chart.ramified_of_neutral D.V D.integral hm
    ((D.chart.ramified_iff D.O).mp hn) D.face)

end ShiftedCoordinates

theorem transferred_zero_of_shifted [∀ y, Fintype (J y)]
    (U : ∀ y, TwistPresentation.{v,w,w',k,a,b,d,s} S y)
    (D : ∀ y, (U y).ShiftedCoordinates)
    (hc : ∀ y, (D y).B.m.RationalChamber) (hs : ∀ y, (D y).B.n.UnramifiedTorus)
    (hr : ∀ y, ¬ (D y).B.m.UnramifiedTorus) (hm : ∀ y, (D y).chart.target.NeutralRoots) :
    (Q.sums q).transferred = 0 := by
  obtain ⟨I, inst, W, hW, hcan⟩ := cancellation U fun y => (D y).ramified (hc y) (hs y) (hr y) (hm y)
  exact (LieDescentRow.sum_eq W hW).trans
    (Finset.sum_eq_zero fun i _ => (W i).value_zero (hcan i))

end TwistPresentation
end Unramified
end Langlands.Endoscopy.Weighted
