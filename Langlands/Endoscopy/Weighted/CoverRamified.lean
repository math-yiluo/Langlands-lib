import Langlands.Endoscopy.Weighted.RamifiedDiagram
import Langlands.Endoscopy.Weighted.CoverBarred

/-! # Cancellation for transfer rows on centralizer faces -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology
open scoped GroupScheme.Lie.FieldLie RationalLie GeometricLie

universe v w w' k a b d s

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace CentralizerArrangement.CoverCells.Heights.Measures

open Langlands.Endoscopy.Weighted.Unramified ActionOrbital
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m₀ : M ⟶ G} {T : TwistedLeviModel B U m₀} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}
  {X₀ : Cv.Representatives.{0,v,w,k}} {n : ℕ} {J : Fin n → Type s}
  {Q : InducedRegular.{a,b,d,0,w',0} F} {B₀ : Alignment X₀ (Q := Q) (J := J)}
  {q : Q.L.rows.regular} {S : SurvivingClasses Q q J} {y : Fin n} {x : J y}

open CharZeroLocalField
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel
variable {A : CentralizerArrangement.{0,v,w,w'} L} {D : Cv.TorusModel} {Z : A.CoverCells D}
  {W : Z.Heights} {m : ∀ c, OrbitMeasure (groupHaar D.S)
    (stabilizer (rationalPoints Cv.cover) (X₀.image c))}

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

/-- A pinned ramified match at one twist of the common Lie orbit. -/
structure RamifiedOrigin (Δ : MatchedFamily S B₀) where
  y : Fin n
  diagram : RamifiedDiagram F (SeparableClosure F)
  refinement : diagram.Refinement (B₀.R y)
  tr : LieOrbitFactor.Transport (Δ.twist y).E.orbit diagram.d
  chars : tr.PullsCharacter
  origin : diagram.d.base = (Δ.twist y).E.orbit.base
  point : ∀ v, tr.point ((Δ.twist y).f v) =
    (GeometricLie.extend (SeparableClosure F) diagram.M.group (refinement.e v)).val

namespace RamifiedOrigin
variable {Δ : MatchedFamily S B₀} (R : RamifiedOrigin Δ)

/-- Both pinned and common factors pull back to the same value at a
refined representative. -/
theorem factor (c : Σ x, (B₀.R R.y).orbit x) :
    Δ.factor (B₀.index R.y c) = R.diagram.d.rationalFactor (R.refinement.point c) := by
  obtain ⟨g, hg⟩ := (Δ.twist R.y).transporter c
  rw [Δ.at_index, LieOrbitFactor.rationalFactor, RamifiedDiagram.Refinement.point,
    ← R.point, hg]
  exact (R.tr.factor_eq R.chars R.origin g).symm

variable (N : W.Measures X₀ m) (r : A.faceIndices)

/-- The change of variables for the measured quotient at this face. -/
def Changes : Prop := R.refinement.Changes ((N.family (fun _ => Δ.factor)).W r)
  (B₀.index R.y)

theorem cancels (h : R.Changes N r) : ((N.family (fun _ => Δ.factor)).W r).Cancels := by
  let C₀ := N.descent S (fun _ => Δ.factor) B₀
  exact R.refinement.cancels _ (C₀.classes R.y r) (C₀.embed R.y r)
    (C₀.points R.y r) R.factor h

end RamifiedOrigin

variable [IsAffineHom M.X.hom] [∀ y, Fintype (J y)] {V : TwistedUnit Q.R.space}

/-- Keep the scalar of each twist and use cancellation on the common
row. The choice of ramified diagram may depend on the face. -/
theorem ramified_descent (hc : ToralOrbitClosedStatement.{0})
    (hp : CoverLieProjectionStatement.{0}) (hr : CoverReductionStatement.{0})
    (ht : CoverTorusMeasuresStatement.{0}) (h : HasExponentialDecomposition T i j)
    (hq : Q.Comparison) (Z : A.CoverCells D)
    (I : Fin n → TwistChart U V) (B₁ : ∀ y x, ClassChart B₀ y x)
    (Y : ∀ y x, JordanPoint S (I y) (B₁ y x)) (K : ∀ y x, Level (Y y x))
    (hvol : ∀ y x, CompactUnit (B₁ y x).orbit.dh)
    (ev : ∀ y x (O : OrbitPair S (I y) (B₁ y x)), (K y x).Evaluation Z O)
    (Δ : MatchedFamily S B₀)
    (charts : ∀ (W : Z.Heights) (m : ∀ c, OrbitMeasure (groupHaar D.S)
      (stabilizer (rationalPoints Cv.cover) (X₀.image c))) (N : W.Measures X₀ m),
      ClassChart.Normalized B₁ m → ∀ r : A.faceIndices, ∃ R : RamifiedOrigin Δ, R.Changes N r) :
    ∃ W : Fin n × A.faceIndices → LieDescentRow.{0,0,0,w',w',k} F,
      LieDescentRow.Groups W (Q.transferTerm q) ∧ ∀ d, (W d).Cancels := by
  obtain ⟨W, m, N, hm, hJ, _⟩ := matched_descent hc hp hr ht h hq Z I B₁ Y K
    (ClassChart.agrees_of_standard D hp B₁ hvol) ev Δ
  refine ⟨_, hJ, fun d => ?_⟩
  obtain ⟨R, hR⟩ := charts W m N hm d.2
  exact (N.descent S (fun _ => Δ.factor) B₀).scaled_cancels d (R.cancels N d.2 hR)

end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
