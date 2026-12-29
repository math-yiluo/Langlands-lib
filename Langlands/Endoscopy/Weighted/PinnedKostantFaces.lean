import Langlands.Endoscopy.Weighted.PinnedFullFamily
import Langlands.Endoscopy.Weighted.PinnedFullKostant

/-! # Hyperspecial calibration and the inverse labels on barred faces -/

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
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace PinnedLevi
universe u l z a' b' i' j' k'
variable {E₀ : Type} [Field E₀] [ValuativeRel E₀] {U₀ : ModelField E₀} [CharZero U₀.F]
  {D : DiagramReference U₀.F} {Q : InducedRegular.{a,b,d,0,w',0} U₀.F}
  {G : GroupScheme (Spec (CommRingCat.of U₀.F))} [IsAffineHom G.X.hom]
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
variable {A} (R : A.FullTransfer) (W : AmbientIntegrals T E) (hn : Q.L.NeutralConjugacy)
  {p : ℕ} (C : CompactLieData.{0,u,l,z,a',b',i',j',k'} U₀ p)
/-- Pinning reduction and geometric comparison at the ordinary origins.
Only contributing faces require Kostant data. -/
structure KostantFaces where
  reduction : R.read.data.Reduction
  realization : (R.reduced reduction).Realization
  reference : CoveringLevi.MatchedPinning.Reference U₀.F
  common : realization.model.bundle = reference.realization.model.bundle
  spaces : BarredSpaces (W.arrangement A.L) C
  origin : ∀ _ : C.Λ, R.OrdinaryOrigin
  lattice : ∀ r, (R.chart.target.orbit.rebase (origin r).u).GeometricLattice
  labels : ∀ r, (lattice r).Labels ((C.row r).X.character (C.row r).b) R.chart.target.dual⁻¹
  kostant : ∀ r, (W.arrangement A.L).faceScalar (spaces.faces r) ≠ 0 → (origin r).Kostant

namespace KostantFaces
variable {R W C} (P : R.KostantFaces W C) (H : HyperspecialRow I K q)

def barred : R.BarredFaces W C where
  spaces := P.spaces
  normalization := R.calibration H P.reduction P.realization P.reference P.common
  origin := P.origin
  lattice := P.lattice
  labels := P.labels
  lift r h := (P.kostant r h).lift H

variable [Fintype J]

theorem coefficient (r : C.Λ) (h : (W.arrangement A.L).faceScalar (P.spaces.faces r) ≠ 0)
    (c : A.shifted.Index) :
    (C.barredRow r).factor ((P.barred H).classes hn r c) = R.factor c := by
  rw [(P.barred H).factor hn r h c]
  change (R.multiplier : ℂ) * R.factor c = R.factor c
  rw [R.multiplier_one H (P.barred H).normalization, Units.val_one, one_mul]

/-- The type three correction and the transporter use the very same class
as the inverse label in the ordinary barred row. -/
theorem corrected (r : C.Λ) (h : (W.arrangement A.L).faceScalar (P.spaces.faces r) ≠ 0)
    (x : J) (c : A.shifted.R.orbit x) :
    (C.barredRow r).factor ((P.barred H).classes hn r ⟨x,c⟩) =
      ((R.read.correctedProduct x : ℂ) * typeThreeCorrection (R.chart.matchedRoots R.roots).q.factor) *
        (W.ω (A.shifted.R.transporter x c) : ℂ) :=
  (P.coefficient hn H r h _).trans (R.corrected H W hn (P.barred H).normalization x c).symm

theorem corrected_of_unramified (hu : (R.chart.matchedRoots R.roots).UnramifiedDoubled)
    (r : C.Λ) (h : (W.arrangement A.L).faceScalar (P.spaces.faces r) ≠ 0)
    (x : J) (c : A.shifted.R.orbit x) :
    (C.barredRow r).factor ((P.barred H).classes hn r ⟨x,c⟩) =
      (R.read.correctedProduct x : ℂ) * (W.ω (A.shifted.R.transporter x c) : ℂ) := by
  rw [P.corrected hn H r h x c, (R.chart.matchedRoots R.roots).typeThree_eq_one hu, mul_one]

end KostantFaces
end FullTransfer
end ExponentialPosition
end PinnedLevi

namespace FullTwists
universe u l z a' b' i' j' k'
variable {E₀ : Type} [Field E₀] [ValuativeRel E₀] {U₀ : ModelField E₀} [CharZero U₀.F]
  {p : ℕ} {Q : InducedRegular.{a,b,d,0,w',0} U₀.F} {q : Q.L.rows.regular}
  (B : FullTwists.{v,w',a,b,d,s} Q q) (C : CompactLieData.{0,u,l,z,a',b',i',j',k'} U₀ p)

/-- A single hyperspecial row calibrates all the surviving twists. -/
structure Hyperspecial where
  row : B.I.HyperspecialRow B.K (Q.dividedIndex q B.W.volume B.W.volume_pos)
  faces : ∀ y, (B.transfer y).KostantFaces B.W.normalized C
  charts : ∀ y, ((faces y).barred row).StandardCharts B.neutral

namespace Hyperspecial
variable {B C} (G : B.Hyperspecial C)

def compared : B.Compared C where
  faces y := (G.faces y).barred G.row
  charts := G.charts

include G in
theorem transferred : (Q.sums q).transferred = (B.factor : ℂ) * C.ordinary :=
  G.compared.transferred

end Hyperspecial
end FullTwists
end Unramified
end Langlands.Endoscopy.Weighted
