import Langlands.Endoscopy.Weighted.PinnedFullOrigin
import Langlands.Endoscopy.Weighted.PinnedBarredRows

/-! # The barred rows of a full ambient matching -/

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

/-- A comparison of the centralizers and their coroot lattices on
each barred face. The labels use the inverse parameter. -/
structure BarredFaces where
  spaces : BarredSpaces (W.arrangement A.L) C
  normalization : R.Normalization
  origin : ∀ _ : C.Λ, R.OrdinaryOrigin
  lattice : ∀ r, (R.chart.target.orbit.rebase (origin r).u).GeometricLattice
  labels : ∀ r, (lattice r).Labels ((C.row r).X.character (C.row r).b) R.chart.target.dual⁻¹
  lift : ∀ r, (W.arrangement A.L).faceScalar (spaces.faces r) ≠ 0 →
    Q.L.U.source.lift I.base * R.chart.target.orbit.value (origin r).u = Q.L.U.target.lift (Q.L.q q.val)

variable [Fintype J]
namespace BarredFaces
variable {R W C} (H : R.BarredFaces W C)

/-- First pass to the quotient at the ordinary origin, then match the
lifts on the coroot lattice. -/
def classes (r : C.Λ) : A.shifted.Index ≃ (C.barredRow r).D.C :=
  ((H.origin r).classes W hn).trans ((H.labels r).classes (H.origin r).B (H.origin r).d
    R.chart.target.Z.torus (H.origin r).hd)

theorem factor (r : C.Λ) (h : (W.arrangement A.L).faceScalar (H.spaces.faces r) ≠ 0)
    (c : A.shifted.Index) : (C.barredRow r).factor (H.classes hn r c) = (R.combined W hn).factor c :=
  ((H.labels r).weight (H.origin r).B (H.origin r).d R.chart.target.Z.torus (H.origin r).hd
    ((H.origin r).classes W hn c)).trans
      ((H.origin r).factor W hn H.normalization (H.lift r h) c).symm

/-- The weighted group summand at the very same representative as in the
coordinate comparison, written as a barred coefficient. -/
theorem comparison (r : C.Λ) (h : (W.arrangement A.L).faceScalar (H.spaces.faces r) ≠ 0)
    (x : J) (c : A.shifted.R.orbit x) :
    ((W.ω (S.g ⟨y,x⟩) : ℂ) * (Q.sums q).factor (S.label ⟨y,x⟩)) *
      (W.ω (A.shifted.R.transporter x c) : ℂ) = (C.barredRow r).factor (H.classes hn r ⟨x,c⟩) :=
  (R.comparison W hn x c).trans (H.factor hn r h ⟨x,c⟩).symm

/-- The remaining geometric comparison concerns the lattices, quotient
measures and parabolic vertices for nonzero faces. -/
structure Measured where
  coord : (R.combined W hn).ForMeasures fun _ _ N => ∀ r,
    (W.arrangement A.L).faceScalar (H.spaces.faces r) ≠ 0 → ∀ c,
      Nonempty (LieDescentRow.Coordinates
        ((N.family (fun _ => (R.combined W hn).factor)).W (H.spaces.faces r))
        (C.barredRow r) c (H.classes hn r c))

variable {H hn}
theorem identifies (P : H.Measured hn) : (R.combined W hn).Identifies C.barredRow := by
  refine ⟨rfl, ?_⟩
  intro Z m₁ N hN
  refine ⟨H.spaces.faces, fun r => ⟨?_⟩⟩
  exact { scalar := H.spaces.scalar r
          classes := H.classes hn r
          factor := H.factor hn r
          coord := fun h c => Classical.choice (P.coord Z m₁ N hN r h c) }

end BarredFaces

/-- Regrouping the original transfer by the common barred rows, with
one centralizer and one system of measures for each surviving twist. -/
theorem barred_groups (A₁ : ∀ y, ExponentialPosition I K S y) (R₁ : ∀ y, (A₁ y).FullTransfer)
    (H : ∀ y, (R₁ y).BarredFaces W C) (P : ∀ y, (H y).Measured hn) :
    LieDescentRow.Groups C.barredRow (Q.transferTerm q) :=
  TwistPresentation.groups C.barredRow (fun y => (R₁ y).combined W hn)
    (fun y => BarredFaces.identifies (P y))

end FullTransfer
end ExponentialPosition
end PinnedLevi
end Unramified
end Langlands.Endoscopy.Weighted
