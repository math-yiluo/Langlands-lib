import Langlands.Endoscopy.Weighted.CoverRamified
import Langlands.Endoscopy.Weighted.CoverLieProjectionProof
import Langlands.Endoscopy.Weighted.InducedRegularProof

/-! # Cover presentations of regular transfer -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v w w' k a b d s u l z a' b' i' j' k'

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

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

/-- The shared geometry and local evaluations on the surviving classes
of one regular argument, before the alternative on barred inertia. -/
structure CoverPresentation (Q : InducedRegular.{a,b,d,0,w',0} F) (q : Q.L.rows.regular) where
  G : GroupScheme (Spec (CommRingCat.of F))
  M : GroupScheme (Spec (CommRingCat.of F))
  [affG : IsAffineHom G.X.hom]
  [affM : IsAffineHom M.X.hom]
  X : Type v
  B : TwistedSpace (rationalPoints G) X
  U : TwistedUnit B
  m₀ : M ⟶ G
  T : TwistedLeviModel B U m₀
  H : Type w
  [group : Group H]
  [top : TopologicalSpace H]
  i : rationalPoints G →* H
  j : X → H
  decomposition : HasExponentialDecomposition T i j
  P : CentralizerPoint T i j
  C : CentralizerModel P
  L : CentralizerLevi C
  Cv : CentralizerCover L
  A : CentralizerArrangement.{0,v,w,w'} L
  D : Cv.TorusModel
  Z : A.CoverCells D
  X₀ : Cv.Representatives.{0,v,w,k}
  n : ℕ
  J : Fin n → Type s
  [finite : ∀ y, Fintype (J y)]
  S : SurvivingClasses Q q J
  B₀ : Alignment X₀ (Q := Q) (J := J)
  V : TwistedUnit Q.R.space
  I : Fin n → TwistChart U V
  R : ∀ y x, ClassChart B₀ y x
  Y : ∀ y x, JordanPoint S (I y) (R y x)
  K : ∀ y x, Level (Y y x)
  volume : ∀ y x, CompactUnit (R y x).orbit.dh
  evaluation : ∀ y x (O : OrbitPair S (I y) (R y x)), (K y x).Evaluation Z O
  Δ : MatchedFamily S B₀

namespace CoverPresentation
attribute [instance] affG affM group top finite

variable {Q : InducedRegular.{a,b,d,0,w',0} F} {q : Q.L.rows.regular}
  (T : CoverPresentation.{v,w,w',k,a,b,d,s} Q q)

/-- Impose a geometric condition at every system of normalized orbit measures. -/
def ForMeasures (p : ∀ (W : T.Z.Heights) (m : ∀ c, OrbitMeasure (groupHaar T.D.S)
    (stabilizer (rationalPoints T.Cv.cover) (T.X₀.image c))), W.Measures T.X₀ m → Prop) : Prop :=
  ∀ W m N, ClassChart.Normalized T.R m → p W m N

def Ramified : Prop := T.ForMeasures fun _ _ N =>
  ∀ r : T.A.faceIndices, ∃ R : RamifiedOrigin T.Δ, R.Changes N r

theorem cancellation (hc : ToralOrbitClosedStatement.{0})
    (hr : CoverReductionStatement.{0}) (ht : CoverTorusMeasuresStatement.{0}) (h : T.Ramified) :
    ∃ (Λ : Type w') (_ : Fintype Λ) (W : Λ → LieDescentRow.{0,0,0,w',w',k} F),
      LieDescentRow.Groups W (Q.transferTerm q) ∧ ∀ d, (W d).Cancels := by
  refine ⟨Fin T.n × T.A.faceIndices, inferInstance, ?_⟩
  exact ramified_descent hc coverLieProjection hr ht T.decomposition
    (Q.comparison unitEvaluation.2.2 movingOrder) T.Z T.I T.R T.Y T.K T.volume T.evaluation T.Δ h

variable {E : Type} [Field E] [ValuativeRel E] {U₀ : ModelField E} [CharZero U₀.F]
  {p : ℕ} {P₀ : InducedRegular.{a,b,d,0,w',0} U₀.F} {q₀ : P₀.L.rows.regular}
  (T₀ : CoverPresentation.{v,w,w',k,a,b,d,s} P₀ q₀)
  (R : CompactLieData.{0,u,l,z,a',b',i',j',k'} U₀ p)

/-- Absolute normalization on each twist, with charts to the ordinary Lie rows. -/
def Barred : Prop := T₀.Δ.Normalized ∧ T₀.ForMeasures fun _ _ N =>
  Nonempty (BarredCharts T₀.Δ N R)

theorem groups (hc : ToralOrbitClosedStatement.{0})
    (hr : CoverReductionStatement.{0}) (ht : CoverTorusMeasuresStatement.{0}) (h : T₀.Barred R) :
    LieDescentRow.Groups R.barredRow (P₀.transferTerm q₀) :=
  barred_descent hc coverLieProjection hr ht T₀.decomposition
    (P₀.comparison unitEvaluation.2.2 movingOrder) T₀.Z T₀.I T₀.R T₀.Y T₀.K T₀.volume
    T₀.evaluation T₀.Δ h.1 h.2

end CoverPresentation
end Unramified
end Langlands.Endoscopy.Weighted
