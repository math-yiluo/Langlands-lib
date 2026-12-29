import Langlands.Endoscopy.Weighted.PinnedFullKostant
import Langlands.Endoscopy.Weighted.LeviArithmeticCalibration

/-! # Arithmetic normalization on the actual surviving diagram points -/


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

variable {I K S y}
local notation "Ω" => SeparableClosure F

namespace HyperspecialRow
variable (H : HyperspecialRow I K q) (S : SurvivingClasses Q q (fun _ : Fin n => J))

/-- The diagram point at the conjugated Levi source of a surviving class. -/
def productPoint (v : Σ _ : Fin n, J) : H.correction.O.diagramLocus (H.target.point (Q.L.q q.val)) := by
  refine ⟨I.geometric H.correction.O (S.source v),?_⟩
  obtain ⟨k,hk⟩ := S.diagram_source v
  obtain ⟨f⟩ := H.target.regular _ ⟨k,_,hk⟩
  exact f.joins diagramExistence diagramGeometricClass H.pin H.pin.fixedRegularDirection
    (H.target.rational _) (I.rational H.correction.compatible _) (H.target.pair k _ _ hk)

theorem source (v : Σ _ : Fin n, J) :
    H.target.leviPoint q H.pin (H.productPoint S v) = S.source v := by
  apply LeviRealization.geometric_injective (H.target.frames H.pin).model
  exact (H.target.leviPoint_spec q H.pin (H.productPoint S v)).1

theorem absolute (v : Σ _ : Fin n, J) :
    H.target.absoluteFactor q H.pin (H.productPoint S v) = S.sourceFactor v := by
  dsimp only [GeometricTarget.absoluteFactor]
  rw [H.source]
  rfl

end HyperspecialRow

namespace ExponentialPosition.FullTransfer
variable {A : ExponentialPosition I K S y} (R : A.FullTransfer) (H : HyperspecialRow I K q)
open RootCharacter

include R in
theorem absolute_product (x : J) :
    H.target.absoluteFactor q H.pin (H.productPoint S ⟨y,x⟩) = (R.read.product x : ℂ) :=
  (H.absolute S _).trans (R.read.source_product x)

include R in
theorem absolute_corrected (x : J) :
    H.target.absoluteFactor q H.pin (H.productPoint S ⟨y,x⟩) =
      (R.read.correctedProduct x : ℂ) * typeThreeCorrection (R.chart.matchedRoots R.roots).q.factor :=
  (H.absolute S _).trans (R.read.corrected x)

/-- Actual absolute comparison before evaluation of the twist constant. -/
theorem absolute_comparison [Fintype J] (W : AmbientIntegrals T E) (hn : Q.L.NeutralConjugacy)
    (x : J) (c : A.shifted.R.orbit x) :
    H.target.absoluteFactor q H.pin (H.productPoint S ⟨y,x⟩) *
      (W.ω (A.shifted.R.transporter x c) : ℂ) = (R.multiplier : ℂ) * R.factor ⟨x,c⟩ := by
  have h := R.comparison W hn x c
  rw [ShiftedClass.ExponentialRow.LeviReading.move (S := S) W.ω W.character.restrict hn] at h
  rw [H.absolute]
  exact h

/-- The restriction of the ambient pinning and its continuous cup data. -/
structure ArithmeticReduction where
  reduction : R.read.data.Reduction
  [normal : Normal F (R.chart.matchedRoots R.roots).K]
  [alg : Algebra (R.chart.matchedRoots R.roots).K Ω]
  [tower : IsScalarTower F (R.chart.matchedRoots R.roots).K Ω]
  [finiteD : Fintype (R.chart.matchedRoots R.roots).D.I]
  [finiteG : Fintype (R.chart.matchedRoots R.roots).G.I]
  [action : MulDistribMulAction (R.reduced reduction).W Ωˣ]
  words : (R.reduced reduction).ArithmeticPinning

namespace ArithmeticReduction
variable {R} (N : R.ArithmeticReduction)

def scalar : ℂˣ := by
  let := N.normal
  let := N.alg
  let := N.tower
  let := N.finiteD
  let := N.finiteG
  let := N.action
  exact N.words.scalar

theorem relative : R.read.pinning.relative = (N.scalar⁻¹ : ℂˣ) := by
  let := N.normal
  let := N.alg
  let := N.tower
  let := N.finiteD
  let := N.finiteG
  let := N.action
  exact (N.reduction.relative R.read.f R.read.square (j := A.low.hom ≫ A.L.rM) rfl R.read.closed
    R.roots).trans N.words.relative

include H in
theorem multiplier : R.multiplier = N.scalar⁻¹ := by
  apply Units.ext
  exact R.read.scalar.trans (by rw [N.relative,R.source_lift H.level,← lift_one (A := A) H,
    inv_mul_cancel,Units.val_one,mul_one])

/-- The integral reference can be given on this pinning or on a second one
with an identification of the based frames. -/
inductive Reference {B₀ : CoveringLevi.MatchedRoots F} [Normal F B₀.K] [Algebra B₀.K Ω]
    [IsScalarTower F B₀.K Ω] [Fintype B₀.D.I] [Fintype B₀.G.I]
    {e₀ : CoveringLevi.MatchedPinning B₀} [MulDistribMulAction e₀.W Ωˣ]
    (D₁ : e₀.ArithmeticPinning) : Prop where
  | direct (r : D₁.IntegralReference)
  | transport {B₁ : CoveringLevi.MatchedRoots F} [Normal F B₁.K] [Algebra B₁.K Ω]
      [IsScalarTower F B₁.K Ω] [Fintype B₁.D.I] [Fintype B₁.G.I]
      {e : CoveringLevi.MatchedPinning B₁} [MulDistribMulAction e.W Ωˣ]
      {D₀ : e.ArithmeticPinning} (c : D₁.Calibration D₀) (r : D₀.IntegralReference)

def Calibrated : Prop := by
  let := N.normal
  let := N.alg
  let := N.tower
  let := N.finiteD
  let := N.finiteG
  let := N.action
  exact Reference N.words

namespace Calibrated
variable {N} (r : N.Calibrated)
include r

theorem scalar_one : N.scalar = 1 := by
  let := N.normal
  let := N.alg
  let := N.tower
  let := N.finiteD
  let := N.finiteG
  let := N.action
  cases r with
  | direct z => exact z.scalar
  | transport t z => exact t.scalar.trans z.scalar

include H

theorem one : R.multiplier = 1 := by rw [N.multiplier H,r.scalar_one,inv_one]

variable [Fintype J] (W : AmbientIntegrals T E) (hn : Q.L.NeutralConjugacy)
include hn

theorem normalized (x : J) (c : A.shifted.R.orbit x) :
    H.target.absoluteFactor q H.pin (H.productPoint S ⟨y,x⟩) *
      (W.ω (A.shifted.R.transporter x c) : ℂ) = R.factor ⟨x,c⟩ := by
  rw [R.absolute_comparison H W hn,r.one H,Units.val_one,one_mul]

theorem corrected (x : J) (c : A.shifted.R.orbit x) :
    ((R.read.correctedProduct x : ℂ) * typeThreeCorrection (R.chart.matchedRoots R.roots).q.factor) *
      (W.ω (A.shifted.R.transporter x c) : ℂ) = R.factor ⟨x,c⟩ := by
  rw [← R.absolute_corrected H,r.normalized H W hn]

theorem correction_iff (x : J) (c : A.shifted.R.orbit x) :
    (R.read.correctedProduct x : ℂ) * (W.ω (A.shifted.R.transporter x c) : ℂ) = R.factor ⟨x,c⟩ ↔
      typeThreeCorrection (R.chart.matchedRoots R.roots).q.factor = 1 := by
  rw [← r.corrected H W hn x c,mul_left_inj' (Units.ne_zero _),eq_comm,
    mul_eq_left₀ (Units.ne_zero _)]

theorem corrected_of_unramified (hu : (R.chart.matchedRoots R.roots).UnramifiedDoubled)
    (x : J) (c : A.shifted.R.orbit x) :
    (R.read.correctedProduct x : ℂ) * (W.ω (A.shifted.R.transporter x c) : ℂ) = R.factor ⟨x,c⟩ := by
  have h := r.corrected H W hn x c
  rwa [(R.chart.matchedRoots R.roots).typeThree_eq_one hu,mul_one] at h

/-- Both the absolute comparison and the point of the integral presentation
use the same refined index. -/
theorem summand (x : J) (c : A.shifted.R.orbit x) :
    H.target.absoluteFactor q H.pin (H.productPoint S ⟨y,x⟩) *
      (W.ω (A.shifted.R.transporter x c) : ℂ) =
        R.chart.target.orbit.rationalFactor (A.shifted.point ⟨x,c⟩) ∧
    (R.presentation W hn).X₀.point ⟨x,c⟩ = A.action.embed (A.shifted.point ⟨x,c⟩) :=
  ⟨r.normalized H W hn x c,(R.same_point W hn ⟨x,c⟩).1⟩

end Calibrated
end ArithmeticReduction
end ExponentialPosition.FullTransfer
end PinnedLevi
end Unramified
end Langlands.Endoscopy.Weighted
