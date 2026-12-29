import Langlands.Endoscopy.Weighted.PinnedFullTransfer
import Langlands.Endoscopy.Weighted.ExponentialCoverCorrection
import Langlands.Endoscopy.Weighted.LeviPinningReduction
import Langlands.Endoscopy.Weighted.PinnedExponentialScalar

/-! # The scalar of a shifted row with full ambient matching -/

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

namespace FullTransfer
variable {A} (R : A.FullTransfer)
open Principal TorusAbelianization GeometricIntegralForms LatticeExponential LeviCoverIndexProof
local notation "Ω" => SeparableClosure F

include R in
theorem trivial_cover (v : rationalPoints R.read.source.cover) :
    Q.L.U.source.char (A.row.equiv
      (rationalPoints.map (R.read.source.q ≫ R.read.source.δ) v)) = 1 := by
  apply (ambient Ω (R.read.placement.choice R.read.source.sc)).trivial_on_sc
    R.read.source.parameter (IsLocallyConstant.const 1)
    (a := rationalPoints.map (R.read.source.q ≫ R.read.source.δ) v)
    (h := pointExtend F Ω R.read.source.cover v)
  · exact fun σ => conjugate_pointExtend R.read.source.cover σ v
  · exact pointExtend_map (R.read.source.q ≫ R.read.source.δ) v

include R in
/-- Cancel the initial exponential using the derived cover of the original Levi. -/
theorem initial_trivial (level : ∀ a ∈ D.M.integralPoints, I.group a ∈ Q.L.U.source.K) :
    Q.L.U.source.char (A.row.equiv A.row.initialPoint.val) = 1 := by
  have := T.isConnectedReductive_ambient.smooth
  have hb := T.bound.of_closedSubgroup R.read.closed
  have := D.redG.smooth
  have : IsAffine D.G.X.left := isAffine_of_isAffineHom D.G.X.hom
  obtain ⟨hn, he⟩ := ((diagramGeometricExp D.G inferInstance).2.2 D.redG hb).1
    (Lie.targetMapLinear (A.low.hom ≫ A.L.rM) F A.shift.basePoint)
    A.row.initialPoint.val |>.mp ((A.row.E.graph _ _).mpr
      ⟨A.row.initial_domain, A.row.initialPoint.property.symm⟩)
  have := R.read.source.sc.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.isAffineHom
  exact CoverDifferential.character_exponential R.read.source.sc D.M D.redM hb hn he
    (Q.L.U.source.char.comp A.row.equiv.toMonoidHom)
    (fun a ha => Q.L.U.source.trivial _ (by rw [A.group]; exact level a ha)) R.trivial_cover

include R in
theorem source_lift (level : ∀ a ∈ D.M.integralPoints, I.group a ∈ Q.L.U.source.K) :
    Q.L.U.source.lift (Q.L.P.left (A.row.equiv A.row.initialPoint.val) A.row.η₀) =
      Q.L.U.source.lift I.base := by
  have hx : A.P.x ∈ D.M.integralPoints := by rw [I.model]; exact A.P.integral
  rw [Q.L.U.source.left, R.initial_trivial level, one_mul, A.torsion_origin,
    Q.L.U.source.left, Q.L.U.source.trivial _ (level _ hx), one_mul]

abbrev reduced (H : R.read.data.Reduction) :=
  H.reduced R.read.f R.read.square (j := A.low.hom ≫ A.L.rM) rfl R.read.closed R.roots

/-- Only the pinning on the Levi needs an unramified reference. -/
structure Normalization where
  level : ∀ a ∈ D.M.integralPoints, I.group a ∈ Q.L.U.source.K
  reduction : R.read.data.Reduction
  realization : (R.reduced reduction).Realization
  reference : CoveringLevi.MatchedPinning.Reference F
  common : realization.model.bundle = reference.realization.model.bundle

namespace Normalization
variable {R} (N : R.Normalization)

include N in
theorem relative : R.read.pinning.relative = 1 :=
  N.reduction.normalized R.read.f R.read.square (j := A.low.hom ≫ A.L.rM) rfl R.read.closed
    R.roots N.reference N.realization N.common

include N in
theorem scalar : R.multiplier =
    (Q.L.U.target.lift (Q.L.q q.val))⁻¹ * Q.L.U.source.lift I.base := by
  apply Units.ext
  exact R.read.scalar.trans (by rw [N.relative, one_mul, R.source_lift N.level])

include N in
theorem one_iff : R.multiplier = 1 ↔ Q.L.U.target.lift (Q.L.q q.val) = Q.L.U.source.lift I.base := by
  rw [N.scalar, inv_mul_eq_one]

end Normalization
end FullTransfer
end ExponentialPosition
end PinnedLevi
end Unramified
end Langlands.Endoscopy.Weighted
