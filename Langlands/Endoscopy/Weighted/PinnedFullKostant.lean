import Langlands.Endoscopy.Weighted.PinnedFullOrigin
import Langlands.Endoscopy.Weighted.PinnedAbsoluteProduct
import Langlands.Endoscopy.Weighted.PinnedNormalizedFactor
import Langlands.Endoscopy.Weighted.PinnedKostantValue

/-! # Full ambient transfer at a hyperspecial row and a Kostant origin -/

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
set_option maxHeartbeats 4200000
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

open Nonstandard GeometricLie StableOrbit LocalDuality LieOrbitFactor
open scoped GeometricLie
open DiagramReferenceCoordinates DiagramUnramifiedAlignment
attribute [local instance] affineSource affineTarget affineEndo affineFixed

/-- Hyperspecial extensions and a torus matching for the target row. Only
its rational exponential and integral semisimple part will enter the lift. -/
structure HyperspecialRow (q : Q.L.rows.regular) where
  correction : Correction K
  target : GeometricTarget I correction
  pin : D.HasPinning
  norms : D.HasRootNorms
  lifts : target.HyperspecialLifts pin
  jordan : DiagramJordan D (target.point (Q.L.q q.val))
  position : target.PositionedDiagram q jordan
  matching : position.Matching pin

variable {I K S y}
namespace HyperspecialRow
variable (H : HyperspecialRow I K q)

include H in
theorem level (a : rationalPoints D.G) (ha : a ∈ D.M.integralPoints) :
    I.group a ∈ Q.L.U.source.K := H.lifts.level _ ((I.intersection a).mp ha)

include H in
/-- A surviving label gives a regular fibre. The original representative
is evaluated by stable transport and the exponential on the endoscopic group. -/
theorem target_one (r : Q.Rep q) : Q.L.U.target.lift (Q.L.q q.val) = 1 := by
  obtain ⟨_, _, d₀, hd, _⟩ := (Q.diagrams q).2 r
  obtain ⟨f⟩ := H.target.regular (Q.L.q q.val) ⟨d₀, _, hd⟩
  rw [H.lifts.target_eq]
  exact H.lifts.chart.value_original H.lifts.killsCover (D.bounds_of_norms T H.norms).2 f
    H.position.representative H.matching.descent.covered.matching.matching.parameter.product

end HyperspecialRow

namespace ExponentialPosition.FullTransfer
variable {A : ExponentialPosition I K S y} (R : A.FullTransfer) (H : HyperspecialRow I K q)

def calibration (B₁ : R.read.data.Reduction) (U₁ : (R.reduced B₁).Realization)
    (ref : CoveringLevi.MatchedPinning.Reference F)
    (he : U₁.model.bundle = ref.realization.model.bundle) : R.Normalization :=
  ⟨H.level, B₁, U₁, ref, he⟩

include H A in
theorem lift_one : Q.L.U.target.lift (Q.L.q q.val) = Q.L.U.source.lift I.base := by
  obtain ⟨x, _⟩ := A.row.reps.covers _ A.shift.base_mem
  exact (H.target_one (S.label ⟨y,x⟩)).trans H.lifts.source.symm

include H in
theorem multiplier_one (N : R.Normalization) : R.multiplier = 1 :=
  N.one_iff.mpr (lift_one (A := A) H)

variable [Fintype J] (W : AmbientIntegrals T E) (hn : Q.L.NeutralConjugacy)

include H hn in
theorem hyperspecial (N : R.Normalization) (x : J) (c : A.shifted.R.orbit x) :
    ((W.ω (S.g ⟨y,x⟩) : ℂ) * (Q.sums q).factor (S.label ⟨y,x⟩)) *
      (W.ω (A.shifted.R.transporter x c) : ℂ) = R.factor ⟨x,c⟩ := by
  rw [R.comparison W hn, R.multiplier_one H N, Units.val_one, one_mul]

open RootCharacter

include H hn in
theorem mw (N : R.Normalization) (x : J) (c : A.shifted.R.orbit x) :
    (R.read.product x : ℂ) * (W.ω (A.shifted.R.transporter x c) : ℂ) = R.factor ⟨x,c⟩ := by
  have he := R.hyperspecial H W hn N x c
  rw [ShiftedClass.ExponentialRow.LeviReading.move (S := S) W.ω W.character.restrict hn,
    R.read.source_product] at he
  exact he

include H hn in
theorem corrected (N : R.Normalization) (x : J) (c : A.shifted.R.orbit x) :
    ((R.read.correctedProduct x : ℂ) * typeThreeCorrection (R.chart.matchedRoots R.roots).q.factor) *
      (W.ω (A.shifted.R.transporter x c) : ℂ) = R.factor ⟨x,c⟩ := by
  have he := R.hyperspecial H W hn N x c
  rw [ShiftedClass.ExponentialRow.LeviReading.move (S := S) W.ω W.character.restrict hn,
    R.read.corrected] at he
  exact he

include H hn in
theorem corrected_of_unramified (N : R.Normalization)
    (hu : (R.chart.matchedRoots R.roots).UnramifiedDoubled) (x : J) (c : A.shifted.R.orbit x) :
    (R.read.correctedProduct x : ℂ) * (W.ω (A.shifted.R.transporter x c) : ℂ) = R.factor ⟨x,c⟩ := by
  have he := R.corrected H W hn N x c
  rw [(R.chart.matchedRoots R.roots).typeThree_eq_one hu, mul_one] at he
  exact he

namespace OrdinaryOrigin
variable {R} (O : R.OrdinaryOrigin)

/-- The Lie splitting and root denominators concern the very target used
by the full matching. -/
structure Kostant where
  data : R.chart.target.Z.splitting.KostantData O.u
  roots : R.chart.target.RootDenominators

namespace Kostant
variable {O} (P : O.Kostant)

omit [Fintype J] in
include P H in
theorem lift : Q.L.U.source.lift I.base * R.chart.target.orbit.value O.u =
    Q.L.U.target.lift (Q.L.q q.val) := by
  rw [CoveringLevi.PinnedLieTarget.kostant_one P.data P.roots, mul_one]
  exact (lift_one (A := A) H).symm

omit [Fintype J] in
include P H in
theorem scalar (N : R.Normalization) : R.multiplier * R.chart.target.orbit.value O.u = 1 :=
  (O.normalized_iff N).mpr (P.lift H)

include P H in
theorem comparison (N : R.Normalization) (x : J) (c : A.shifted.R.orbit x) :
    ((W.ω (S.g ⟨y,x⟩) : ℂ) * (Q.sums q).factor (S.label ⟨y,x⟩)) *
      (W.ω (A.shifted.R.transporter x c) : ℂ) = O.weight (O.classes W hn ⟨x,c⟩) :=
  O.normalized W hn N (P.lift H) x c

end Kostant
end OrdinaryOrigin
end ExponentialPosition.FullTransfer
end PinnedLevi
end Unramified
end Langlands.Endoscopy.Weighted
