import Langlands.Endoscopy.Weighted.PinnedShiftedLevi
import Langlands.Endoscopy.Weighted.LeviSourceFactor

/-! # Ramified descent from matched shifted Levis -/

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

open DiagramUnramifiedCharts GaloisPointComparison TwistedConjugacy
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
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
  {n : ℕ} {J : Type s} [Fintype J] {q : Q.L.rows.regular}
  (I : PinnedLevi T E) (K : PinnedField T) (S : SurvivingClasses Q q (fun _ : Fin n => J)) (y : Fin n)

open Nonstandard GeometricLie StableOrbit LocalDuality

namespace ShiftedLevi
variable {I K S y} (A : ShiftedLevi I K S y)

/-- The pinned Lie target at one twist and the transport of the matched
expansion into that target. Only the actual orbit points must agree. -/
structure Matched where
  T₀ : CommGroupScheme (Spec (CommRingCat.of F))
  chart : A.shift.PinnedChart T₀
  face : A.V₁.Face
  O : LocalField.TopologicalData F chart.L
  integral : LiePinnedIntegral O A.N A.H₁
  expansion : CoveringLevi.MatchedExpansion S y A.R A.levi
  transport : LieOrbitFactor.Transport expansion.E.orbit chart.target.orbit
  character : chart.target.CharacterTransport expansion.E transport
  points : ∀ c, (GeometricLie.extend (SeparableClosure F) A.M.group (A.point c)).val =
    transport.point (expansion.f (scOrbitPoint A.R.π A.R.pr A.R.X c))

namespace Matched
variable {A} (U₁ : A.Matched) (W : AmbientIntegrals T E) (hn : Q.L.NeutralConjugacy)

def scalar : ℂˣ := U₁.expansion.scalar U₁.chart.target

def factor (c : A.Index) := U₁.chart.target.orbit.rationalFactor (A.point c)

include hn in
omit [Fintype J] in
/-- First move the original factor, then pass to the refined point and
compare the two Lie bases. The component index is accounted for in the
move to the source factor. -/
theorem comparison (x : J) (c : A.R.orbit x) :
    ((W.ω (S.g ⟨y,x⟩) : ℂ) * (Q.sums q).factor (S.label ⟨y,x⟩)) *
      (W.ω (A.R.transporter x c) : ℂ) = (U₁.scalar : ℂ) * U₁.factor ⟨x,c⟩ := by
  -- Moving the source coefficient uses only the character and the labels.
  let C₀ : ClassDescent S (Empty.elim : Empty → LieDescentRow.{0,0,0,0,0,0} F) :=
    { ω := W.ω, A := fun _ => A.R, levi := fun _ => A.levi, κ := fun _ => U₁.scalar
      classes := fun _ t => t.elim, embed := fun _ t => t.elim, points := fun _ t => t.elim }
  have he := S.moved_sourceFactor C₀ W.character.restrict hn ⟨y,x⟩
  have ht := DFunLike.congr_fun W.character.restrict
    (CoveringLevi.MatchedExpansion.leviTransporter (P := Q) (J := fun _ : Fin n => J)
      (y := y) (A := A.R) (h := A.levi) x c)
  exact (congrArg₂ (· * ·) he (congrArg Units.val ht)).trans
    (U₁.expansion.compare_source U₁.transport U₁.character x c (A.point ⟨x,c⟩) (U₁.points _))

/-- The group presentation uses the multiplier with its ratio of bases
and the rational factors of the shifted chart. -/
def descent : TwistPresentation S y :=
  (A.geometry W.ω U₁.scalar).presentation W rfl U₁.factor (U₁.comparison W hn)

/-- The covering motion is on the same Lie points as the factor
comparison. Pulling back the covering isomorphism recovers the given
coordinates on the covering Levi. -/
def coordinates : (U₁.descent W hn).ShiftedCoordinates where
  M := A.M
  N := A.N
  Y := A.Y
  B := A.shift
  T₀ := U₁.T₀
  chart := U₁.chart
  V := A.V₁
  face := U₁.face
  H₀ := A.H₁
  O := U₁.O
  integral := U₁.integral
  action := A.action
  group := A.upper.trans (rationalPoints.mapEquiv A.action.e)
  equivariant g v := by
    change A.R.S at g
    change A.R.W at v
    change Lie.targetMapLieHom A.action.e.hom F (A.read (A.R.π g • v)) =
      rationalPoints.map A.action.e.hom (A.upper g) • Lie.targetMapLieHom A.action.e.hom F (A.read v)
    rw [LeviDescentActual.smul_targetMapLieHom, A.equivariantSC]
  presentation := by
    have he : (fun v : A.R.W => (Lie.targetEquiv A.action.e F).symm (A.action.embed (A.read v))) =
        (A.read : A.R.W → Space A.M.group) := funext fun v => (Lie.targetEquiv A.action.e F).symm_apply_apply _
    change A.shift.Presentation A.R (fun v => (Lie.targetEquiv A.action.e F).symm (A.action.embed (A.read v)))
    rw [he]
    exact A.presentation
  factors := by
    funext c
    exact congrArg U₁.chart.target.orbit.rationalFactor ((Lie.targetEquiv A.action.e F).symm_apply_apply (A.point c)).symm

end Matched

set_option maxHeartbeats 4800000 in
/-- Vanishing of the group transfer for a ramified source. The original
ambient character and formula are common. The shifted expansions and
pinned integral data can differ from one twist to the next. -/
theorem transferred_zero (W : AmbientIntegrals T E) (hn : Q.L.NeutralConjugacy)
    (A₁ : ∀ y, ShiftedLevi I K S y) (U₁ : ∀ y, (A₁ y).Matched)
    (hc : ∀ y, (A₁ y).shift.m.RationalChamber) (hs : ∀ y, (A₁ y).shift.n.UnramifiedTorus)
    (hr : ∀ y, ¬ (A₁ y).shift.m.UnramifiedTorus) (hm : ∀ y, (U₁ y).chart.target.NeutralRoots) :
    (Q.sums q).transferred = 0 :=
  TwistPresentation.transferred_zero_of_shifted (fun y => (U₁ y).descent W hn)
    (fun y => (U₁ y).coordinates W hn) hc hs hr hm

end ShiftedLevi
end PinnedLevi
end Unramified
end Langlands.Endoscopy.Weighted
