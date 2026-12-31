import Langlands.Endoscopy.Weighted.ReferenceInertiaSigns
import Langlands.Endoscopy.Weighted.ReferencePeriodWeights
import Langlands.Endoscopy.Weighted.PinnedContributingTransfer

/-! # Hyperspecial normalization from the covering model and the two pinnings -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel Classical MatrixGroups
namespace Langlands.Endoscopy.Weighted
open WeylCup WeylCup.AbsoluteTorus
set_option maxHeartbeats 4200000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace CoveringLevi.MatchedPinning.ArithmeticPinning
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {R : MatchedRoots F} [Normal F R.K] [Algebra R.K (SeparableClosure F)]
  [IsScalarTower F R.K (SeparableClosure F)] [Fintype R.D.I] [Fintype R.G.I]
  {E : MatchedPinning R} [MulDistribMulAction E.W (SeparableClosure F)ˣ]
  (D : E.ArithmeticPinning)
  {R₀ : MatchedRoots F} [Normal F R₀.K] [Algebra R₀.K (SeparableClosure F)]
  [IsScalarTower F R₀.K (SeparableClosure F)] [Fintype R₀.D.I] [Fintype R₀.G.I]
  {E₀ : MatchedPinning R₀} [MulDistribMulAction E₀.W (SeparableClosure F)ˣ]
  (D₀ : E₀.ArithmeticPinning)
attribute [local instance] ArithmeticPinning.grp ArithmeticPinning.gM ArithmeticPinning.gN
  ArithmeticPinning.gM' ArithmeticPinning.gN' ArithmeticPinning.gA ArithmeticPinning.gB
  ArithmeticPinning.gF ArithmeticPinning.coeff
local notation "Ω" => SeparableClosure F

/-- Compare the given arithmetic pinning with one realized on a reductive
model. The model uses the target rank one maps of the geometric identification.
The action on the dual generators uses the source of the contravariant map. -/
structure BasedComparison where
  coord : PhaseCoordinates D.w₂
  coord₀ : PhaseCoordinates D₀.w₂
  unit : D.tori.χ₀ coord.period = MonoidHom.id Ωˣ
  unit₀ : D₀.tori.χ₀ coord₀.period = MonoidHom.id Ωˣ
  lattice : LatticeMap R.D.datum R₀.D.datum
  simple : ∀ i : R₀.D.base.flip.support, lattice.idx.symm i.val ∈ R.D.base.flip.support
  geo : (D.pair.geom.restrictTo (D.reindex D₀)).BasedMap D₀.pair.geom lattice R.D.base.flip
    (D.periods.g.restrictTo (D.reindex D₀)) D₀.periods.g
  dual : D₀.pair.dual.BasedMap (D.pair.dual.restrictTo (D.reindex D₀)) lattice.dual R₀.D.base
    D₀.dualCover (D.dualCover.restrictTo (D.reindex D₀))
  model : WordPair.IntegralChart.BasedModel D₀.p D₀.periods R₀.D.base
    (fun i => geo.outer.right ⟨lattice.idx.symm i.val,simple i⟩)
  signs : WordPair.PairedSigns D₀.periods R₀.D.base dual.outer.left
  lengths : D₀.Lengths

namespace BasedComparison
variable {D D₀} (c : D.BasedComparison D₀)

/-- Both families of fundamental weights come from evaluation of the scalar period. -/
def calibration : D.Calibration D₀ where
  coord := c.coord
  coord₀ := c.coord₀
  period := c.unit.trans c.unit₀.symm
  lattice := c.lattice
  geo := c.geo
  dual := c.dual
  geoWeights := (D.weights c.coord c.unit).1
  dualWeights := (D₀.weights c.coord₀ c.unit₀).2

def index (i : R₀.D.base.flip.support) : R.D.base.flip.support :=
  ⟨c.lattice.idx.symm i.val,c.simple i⟩

theorem diagonal (i : R₀.D.base.flip.support) (t : Ωˣ) :
    c.geo.outer.right (c.index i) (FoldedLift.diagonal t) =
      D₀.pair.geom.j (D₀.periods.geo.coroot i.val t) := by
  rw [c.geo.target]
  simp only [index,Equiv.apply_symm_apply]

include c in
theorem projection (i : R₀.D.base.flip.support) (t : Ωˣ) :
    D₀.pair.geom.ad (D₀.periods.g.π (D₀.periods.geo.coroot i.val t)) =
      D₀.pair.geom.π (D₀.pair.geom.j (D₀.periods.geo.coroot i.val t)) := by
  simpa only [index,Equiv.apply_symm_apply] using c.geo.right (c.index i) t

/-- Obtain the integral representative, its period tests, and dual inertia
for the same reference frame. -/
def integral : D₀.IntegralReference := by
  let A := c.model.chart c.diagonal c.projection
  let B : A.Model D₀.p := c.model.model c.diagonal c.projection
  let u := (D₀.weights c.coord₀ c.unit₀).1
  let h := c.signs.dualInertia D₀.weil B u D₀.dualCover c.dual.source_equivariant
  exact IntegralReference.ofTori D₀ c.lengths c.coord₀ c.unit₀ A B h

include c

theorem scalar : D.scalar = 1 := c.calibration.scalar.trans c.integral.scalar

theorem relative : E.relative = 1 := c.calibration.normalized c.integral

theorem reference : Unramified.PinnedLevi.ExponentialPosition.FullTransfer.ArithmeticReduction.Reference D :=
  .transport c.calibration c.integral

end BasedComparison

/-- Existence of a reference model on a possibly different arithmetic pinning. -/
inductive Modeled : Prop where
  | ofComparison {B : MatchedRoots F} [Normal F B.K] [Algebra B.K Ω]
      [IsScalarTower F B.K Ω] [Fintype B.D.I] [Fintype B.G.I]
      {e : MatchedPinning B} [MulDistribMulAction e.W Ωˣ] {d : e.ArithmeticPinning}
      (c : D.BasedComparison d)

end CoveringLevi.MatchedPinning.ArithmeticPinning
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

variable {I K S y}
namespace ExponentialPosition.FullTransfer.ArithmeticReduction
variable {A : ExponentialPosition I K S y} {R : A.FullTransfer} (N : R.ArithmeticReduction)

def HasModel : Prop := by
  let := N.normal
  let := N.alg
  let := N.tower
  let := N.finiteD
  let := N.finiteG
  let := N.action
  exact N.words.Modeled

theorem calibrated_of_model (h : N.HasModel) : N.Calibrated := by
  let := N.normal
  let := N.alg
  let := N.tower
  let := N.finiteD
  let := N.finiteG
  let := N.action
  cases h with
  | ofComparison c => exact c.reference

include N in
theorem multiplier_of_model (H : HyperspecialRow I K q) (h : N.HasModel) : R.multiplier = 1 :=
  (N.calibrated_of_model h).one H

end ExponentialPosition.FullTransfer.ArithmeticReduction

namespace HyperspecialRow
variable (H : HyperspecialRow I K q) (S : SurvivingClasses Q q (fun _ : Fin n => J))
  [Fintype J] (W : AmbientIntegrals T E) (hn : Q.L.NeutralConjugacy)

include hn in
/-- Every contributing diagram, with one refined index for both factors
and the point of the Lie integral. -/
theorem all_normalized_of_models (row : H.target.Row q)
    (A₁ : ∀ y, ExponentialPosition I K S y) (R₁ : ∀ y, (A₁ y).FullTransfer)
    (N : ∀ y, (R₁ y).ArithmeticReduction) (r : ∀ y, (N y).HasModel)
    (δ : H.correction.O.diagramLocus (H.target.point (Q.L.q q.val)))
    (hc : H.target.Contributes H.pin δ) :
    ∃ (y : Fin n) (x : J) (a : Q.M), Q.L.P.conj a (H.target.leviPoint q H.pin δ) = S.source ⟨y,x⟩ ∧
      ∀ c : (A₁ y).shifted.R.orbit x,
        H.target.weighted H.pin S W (A₁ y) δ a ⟨x,c⟩ =
          (R₁ y).chart.target.orbit.rationalFactor ((A₁ y).shifted.point ⟨x,c⟩) ∧
        ((R₁ y).presentation W hn).X₀.point ⟨x,c⟩ = (A₁ y).action.embed ((A₁ y).shifted.point ⟨x,c⟩) :=
  H.all_normalized S W hn row A₁ R₁ N (fun y => (N y).calibrated_of_model (r y)) δ hc

end HyperspecialRow
end PinnedLevi
end Unramified
end Langlands.Endoscopy.Weighted
