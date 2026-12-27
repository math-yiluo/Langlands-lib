import Langlands.Endoscopy.Weighted.PinnedExponentialResidual
import Langlands.Endoscopy.Weighted.PinnedExponentialTransfer
import Langlands.Endoscopy.Weighted.LeviFullReduction

/-! # The absolute scalar at the initial shifted exponential -/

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
open LeviCoverIndexProof
variable {I K S y} (A : ExponentialPosition I K S y)
local notation "Ω" => SeparableClosure F

theorem torsion_origin : A.row.η₀ = Q.L.P.left (I.group A.P.x) I.base := by
  apply Q.L.injective
  rw [A.origin, I.incl, I.point, CentralizerPoint.point, E.left, I.origin]
  rfl

namespace Transfer
variable {A} (R : A.Transfer)

include R in
/-- The source character is trivial on the rational image of the
covering component, by the torus parameter in the original Levi. -/
theorem covering_trivial (g : rationalPoints A.M.group) :
    Q.L.U.source.char (A.row.equiv
      (rationalPoints.map (A.shift.D.f ≫ A.low.hom ≫ A.L.rM) g)) = 1 := by
  let v := rationalPoints.map R.matching.f g
  apply R.read.matched.Ab.trivial_on_sc R.read.matched.param R.read.matched.regular
    (h := pointExtend F Ω R.C₀ v)
  · intro σ
    exact conjugate_pointExtend R.C₀ σ v
  · change pointExtend F Ω D.G (A.row.equiv.symm (A.row.equiv _)) =
      pointExtend F Ω R.C₀ v ≫ (R.π ≫ R.δ).hom.hom
    rw [MulEquiv.symm_apply_apply, ← R.matching.square, ← rationalPoints_map_map,
      pointExtend_map (R.π ≫ R.δ)]

include R in
/-- The initial exponential has trivial source character even if the
initial representative itself does not belong to the hyperspecial. -/
theorem initial_trivial (level : ∀ a ∈ D.M.integralPoints, I.group a ∈ Q.L.U.source.K) :
    Q.L.U.source.char (A.row.equiv A.row.initialPoint.val) = 1 := by
  have hk : A.row.equiv A.residual ∈ Q.L.U.source.K := by
    rw [A.group]
    exact level _ A.residual_mem
  have he := Q.L.U.source.trivial _ hk
  rw [residual, map_mul, map_mul, R.covering_trivial, mul_one] at he
  exact he

include R in
theorem source_lift (level : ∀ a ∈ D.M.integralPoints, I.group a ∈ Q.L.U.source.K) :
    Q.L.U.source.lift (Q.L.P.left (A.row.equiv A.row.initialPoint.val) A.row.η₀) =
      Q.L.U.source.lift I.base := by
  have hx : A.P.x ∈ D.M.integralPoints := by rw [I.model]; exact A.P.integral
  rw [Q.L.U.source.left, R.initial_trivial level, one_mul, A.torsion_origin,
    Q.L.U.source.left, Q.L.U.source.trivial _ (level _ hx), one_mul]

/-- Comparison to one unramified Weyl calculation. The torus at this
particular row may have ramified splitting field. -/
structure Normalization where
  level : ∀ a ∈ D.M.integralPoints, I.group a ∈ Q.L.U.source.K
  realization : (R.matching.pinning R.roots).Realization
  reference : CoveringLevi.MatchedPinning.Reference F
  common : realization.model.bundle = reference.realization.model.bundle

namespace Normalization
variable {R} (N : R.Normalization)

include N in
theorem scalar : R.multiplier =
    (Q.L.U.target.lift (Q.L.q q.val))⁻¹ * Q.L.U.source.lift I.base := by
  rw [← R.source_lift N.level, Q.L.U.target.lift_eq R.read.ho', Q.L.U.source.lift_eq R.read.ho]
  exact N.reference.multiplier N.realization N.common _ _ _ _ R.read.matched.characters.restriction

include N in
theorem one_iff : R.multiplier = 1 ↔ Q.L.U.target.lift (Q.L.q q.val) = Q.L.U.source.lift I.base := by
  rw [N.scalar, inv_mul_eq_one]

include N in
/-- An integral conjugate on the target side suffices if the conjugator
preserves the target character under the twisting action. -/
theorem one_of_conjugate (hbase : Q.L.U.source.lift I.base = 1)
    (g : Q.L.M') (hg : Q.L.U.target.char (Q.L.Q.ad R.read.o' g) = Q.L.U.target.char g)
    (hmem : Q.L.Q.conj g (Q.L.q q.val) ∈ (Q.L.U.target.extension R.read.o').coset) :
    R.multiplier = 1 := by
  rw [N.one_iff, hbase, Q.L.U.target.lift_eq R.read.ho']
  have he := (Q.L.U.target.extension R.read.o').value_conj g (Q.L.q q.val) R.read.o'
  rw [ExtensionData.value_of_mem _ hmem] at he
  simpa only [UnramifiedLift.extension, hg, inv_mul_cancel, one_mul] using he.symm

end Normalization
end Transfer
end ExponentialPosition
end PinnedLevi
end Unramified
end Langlands.Endoscopy.Weighted
