import Langlands.Endoscopy.Weighted.PinnedExponentialRow
import Langlands.Endoscopy.Weighted.CentralResidual
import Langlands.Endoscopy.Weighted.DerivedCoverBound

/-! # Removing the covering exponential in the original Levi -/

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

theorem upper_bound : WaldspurgerGroupBound F A.M.group := by
  have h := IsConnectedReductive.of_fieldExtension (K := Ω) A.M.pin.isConnectedReductive
  have := h.smooth
  have := h.connectedSpace
  have := A.Cv.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.smooth
  have := A.Cv.representsR.1
  have : Mono (A.action.e.hom ≫ A.Cv.iR).hom.hom := by
    rw [Grp.comp_hom_hom]
    infer_instance
  exact (A.P.bound.of_derivedCover A.Cv.isCover).of_closedSubgroup
    (HomImage.isClosedSubgroup_of_mono (A.action.e.hom ≫ A.Cv.iR))

/-- The rational exponential of the negative covering component. -/
def negative : {v : rationalPoints A.M.group //
    IsTopNilpotent A.M.group (-A.Y) ∧ IsLieExponential A.M.group (-A.Y) v} := by
  have h := IsConnectedReductive.of_fieldExtension (K := Ω) A.M.pin.isConnectedReductive
  have := h.smooth
  apply Classical.indefiniteDescription
  obtain ⟨g, hg⟩ := exists_pointExtend_eq A.M.group A.row.split.b.val A.row.split.fixed
  refine ⟨g⁻¹, ((diagramGeometricExp A.M.group inferInstance).2.2 h A.upper_bound).1 _ _ |>.mp ?_⟩
  apply (A.row.upper.graph _ _).mpr
  change lieKernelMapLinear A.M.group (Algebra.ofId F Ω) (-A.Y) ∈ A.row.upper.domain ∧
    A.row.upper.exp (lieKernelMapLinear A.M.group (Algebra.ofId F Ω) (-A.Y)) =
      pointExtend F Ω A.M.group g⁻¹
  rw [map_neg, map_inv, hg]
  refine ⟨A.row.domain, ?_⟩
  exact (inv_inv _).symm

/-- Residual point computed in the original Levi. -/
def residual : rationalPoints D.G :=
  A.row.initialPoint.val * rationalPoints.map (A.shift.D.f ≫ A.low.hom ≫ A.L.rM) A.negative.val

theorem residual_mem : A.residual ∈ D.M.integralPoints := by
  have hp : DiagramExpPair D.G
      (leviLieTransport Ω (A.low.hom ≫ A.L.rM) A.shift.basePoint)
      (twistRationalMap F D.G A.row.initialPoint.val) :=
    (A.row.E.graph _ _).mpr ⟨A.row.initial_domain, A.row.initialPoint.property.symm⟩
  obtain ⟨hn, u, he, hu⟩ := A.L.log_of_pair A.low.hom hp
  let r := rationalPoints.map A.low.hom (rationalPoints.map A.shift.D.f A.negative.val)
  let v := rationalPoints.map (A.L.l ≫ A.L.p) r
  let X₁ := A.L.exponentialVector A.low.hom A.shift.basePoint
  let Y₁ := A.L.exponentialVector A.low.hom (Lie.targetMapLinear A.shift.D.f F (-A.Y))
  have hsum : X₁ + Y₁ = A.L.exponentialVector A.low.hom A.shift.Z := by
    simp only [X₁, Y₁, CentralizerLevi.exponentialVector, ShiftedClass.basePoint,
      DiagramShiftData.shift, map_neg, map_add]
    rw [add_right_comm, add_neg_cancel, zero_add]
  have hfix : Lie.elementCentralizer A.P.D (X₁ + Y₁).toMul = ⊤ := by
    rw [hsum]
    obtain ⟨red⟩ := A.torus.exists_reduction coverReduction_proof
    obtain ⟨z, hz⟩ := (red.lie _).mpr A.central
    rw [← hz]
    apply Lie.elementCentralizer_eq_top_of_mem_center_lie
    exact red.central _ z.toMul.val
  let R : CentralResidual A.P.D :=
    { X := X₁, Y := Y₁, u := u, v := v, first := ⟨hn, he⟩
      second := ⟨((A.negative.property.1.map A.shift.D.f).map A.low.hom).map (A.L.l ≫ A.L.p),
        ((A.negative.property.2.map A.shift.D.f).map A.low.hom).map (A.L.l ≫ A.L.p)⟩
      fixed := hfix }
  have hlevel := A.C.map_incl_mem (R.integral A.C.model A.C.reductive A.P.bound)
  change rationalPoints.map A.P.incl (u * rationalPoints.map (A.L.l ≫ A.L.p) r) ∈ U.K at hlevel
  rw [map_mul, hu, A.L.map_incl_map, ← map_mul] at hlevel
  rw [I.model]
  apply (congrArg (fun H : Subgroup (rationalPoints D.G) => A.residual ∈ H) T.levelM).mp
  unfold r at hlevel
  rw [rationalPoints_map_map A.low.hom A.L.rM, rationalPoints_map_map] at hlevel
  exact hlevel

end ExponentialPosition
end PinnedLevi
end Unramified
end Langlands.Endoscopy.Weighted
