import Langlands.Endoscopy.Weighted.PinnedFullScalar
import Langlands.Endoscopy.Weighted.PinnedOrdinaryOrigin

/-! # Ordinary classes of a shifted row matched in the full ambient group -/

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

open Nonstandard GeometricLie StableOrbit LocalDuality LieOrbitFactor
open scoped GeometricLie

namespace ExponentialPosition
variable {I K S y} (A : ExponentialPosition I K S y)

attribute [local instance] finiteTypeUpper
namespace FullTransfer
variable {A} (R : A.FullTransfer)
local notation "Ω" => SeparableClosure F
local notation "G₀" => Points Ω A.M.group

/-- The new base, class transporters and the torus class map. There
is no normalization condition in this choice. -/
structure OrdinaryOrigin where
  u : Transporter G₀ (GeometricLie.extend Ω A.M.group A.Y)
  B : LieClassPoints G₀ (newBase u)
  d : TorusH1 F Ω R.T₀ ≃* TorusClasses F Ω R.T₀
  hd : IsTorusClassMap F Ω R.T₀ d

variable [Fintype J] (W : AmbientIntegrals T E) (hn : Q.L.NeutralConjugacy)

namespace OrdinaryOrigin
variable {R} (O : R.OrdinaryOrigin)

abbrev Classes := RationalClasses G₀ (newBase O.u)

def weight (c : O.Classes) := R.chart.target.ordinaryWeight O.u O.d (O.B.repr c)

def classes : A.shifted.Index ≃ O.Classes :=
  CoveringLevi.PinnedLieTarget.classEquiv O.u (R.representatives W hn)

/-- Keep both origins visible. This identity also applies when their
individual values are nontrivial. -/
theorem coefficient (c : A.shifted.Index) :
    (R.combined W hn).factor c =
      ((R.multiplier * R.chart.target.orbit.value O.u : ℂˣ) : ℂ) * O.weight (O.classes W hn c) := by
  change (R.multiplier : ℂ) * R.chart.target.orbit.rationalFactor (A.shifted.point c) = _
  rw [R.chart.target.rationalFactor_eq_weight O.u (R.representatives W hn) O.d O.hd O.B c,
    ← mul_assoc]
  rfl

omit [Fintype J] in
theorem normalized_iff (N : R.Normalization) :
    R.multiplier * R.chart.target.orbit.value O.u = 1 ↔
      Q.L.U.source.lift I.base * R.chart.target.orbit.value O.u = Q.L.U.target.lift (Q.L.q q.val) := by
  rw [N.scalar, mul_assoc, inv_mul_eq_one, eq_comm]

theorem factor (N : R.Normalization)
    (h : Q.L.U.source.lift I.base * R.chart.target.orbit.value O.u = Q.L.U.target.lift (Q.L.q q.val))
    (c : A.shifted.Index) : (R.combined W hn).factor c = O.weight (O.classes W hn c) := by
  rw [O.coefficient W hn c, (O.normalized_iff N).mpr h, Units.val_one, one_mul]

/-- At the same inverse translate as the integral, both the group and Lie
origin contributions are explicit. -/
theorem comparison (x : J) (c : A.shifted.R.orbit x) :
    ((W.ω (S.g ⟨y,x⟩) : ℂ) * (Q.sums q).factor (S.label ⟨y,x⟩)) *
        (W.ω (A.shifted.R.transporter x c) : ℂ) =
      ((R.multiplier * R.chart.target.orbit.value O.u : ℂˣ) : ℂ) * O.weight (O.classes W hn ⟨x,c⟩) :=
  (R.comparison W hn x c).trans (O.coefficient W hn ⟨x,c⟩)

theorem normalized (N : R.Normalization)
    (h : Q.L.U.source.lift I.base * R.chart.target.orbit.value O.u = Q.L.U.target.lift (Q.L.q q.val))
    (x : J) (c : A.shifted.R.orbit x) :
    ((W.ω (S.g ⟨y,x⟩) : ℂ) * (Q.sums q).factor (S.label ⟨y,x⟩)) *
      (W.ω (A.shifted.R.transporter x c) : ℂ) = O.weight (O.classes W hn ⟨x,c⟩) :=
  (R.comparison W hn x c).trans (O.factor W hn N h ⟨x,c⟩)

end OrdinaryOrigin
end FullTransfer
end ExponentialPosition
end PinnedLevi
end Unramified
end Langlands.Endoscopy.Weighted
