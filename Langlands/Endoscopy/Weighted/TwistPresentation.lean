import Langlands.Endoscopy.Weighted.TwistExpansion
import Langlands.Endoscopy.Weighted.CoverLieProjectionProof
import Langlands.Endoscopy.Weighted.CoverReductionProof
import Langlands.Endoscopy.Weighted.CoverTorusMeasuresProof
import Langlands.Endoscopy.Weighted.ToralOrbitClosedProof
import Langlands.Endoscopy.Weighted.InducedRegularProof

/-! # Local presentations of the surviving twists -/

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

variable {n : ℕ} {J : Fin n → Type s} {Q : InducedRegular.{a,b,d,0,w',0} F}
  {q : Q.L.rows.regular}

/-- One twist with its own ambient centralizer and face set. The group
labels and the denominator are determined by the full surviving family. -/
structure TwistPresentation (S : SurvivingClasses Q q J) (y : Fin n) where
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
  B₀ : Alignment X₀ (Q := Q) (J := J)
  V : TwistedUnit Q.R.space
  E : TwistChart U V
  R : ∀ x, ClassChart B₀ y x
  Y : ∀ x, JordanPointWithInclusions S E (R x)
  K : ∀ x, TwistLevel (Y x)
  volume : ∀ x, CompactUnit (R x).orbit.dh
  evaluation : ∀ x (O : OrbitPair S E (R x)), CompactUnit O.original.dh → (K x).Evaluation Z O
  factor : X₀.I → ℂ
  comparison : ∀ x (c : (B₀.R y).orbit x),
    ((B₀.ω (S.g ⟨y,x⟩) : ℂ) * (Q.sums q).factor (S.label ⟨y,x⟩)) *
      (B₀.ω ((B₀.R y).transporter x c) : ℂ) = (B₀.κ y : ℂ) * factor (B₀.index y ⟨x,c⟩)

namespace TwistPresentation
attribute [instance] affG affM group top

variable {S : SurvivingClasses Q q J} {y : Fin n} (T : TwistPresentation.{v,w,w',k,a,b,d,s} S y)

/-- Conditions on the faces for every system of measures with the
prescribed covering normalization. -/
def ForMeasures (p : ∀ (W : T.Z.Heights) (m : ∀ c, OrbitMeasure (groupHaar T.D.S)
    (stabilizer (rationalPoints T.Cv.cover) (T.X₀.image c))), W.Measures T.X₀ m → Prop) : Prop :=
  ∀ W m N, ClassChart.NormalizedAt T.R m → p W m N

variable [∀ y, Fintype (J y)]

/-- Use the same representative for the transfer factor and the integral
at every face of the local cover. -/
theorem expansion :
    ∃ (W : T.Z.Heights) (m : ∀ c, OrbitMeasure (groupHaar T.D.S)
        (stabilizer (rationalPoints T.Cv.cover) (T.X₀.image c))) (N : W.Measures T.X₀ m),
      ClassChart.NormalizedAt T.R m ∧
      (N.descent S (fun _ => T.factor) T.B₀).IntegralAt y ∧
      (N.descent S (fun _ => T.factor) T.B₀).FactorAt y := by
  obtain ⟨W, m, N, hm, hJ⟩ := expansion_at toralOrbitClosed coverLieProjection
    coverReduction_proof coverTorusMeasures T.decomposition
    (Q.comparison unitEvaluation.2.2 movingOrder) T.Z T.R T.Y T.K T.volume T.evaluation
  exact ⟨W, m, N, hm, hJ _, fun x c _ => T.comparison x c⟩

variable {Λ : Type z} [Fintype Λ] (B : Λ → LieDescentRow.{0,a',b',i',j',k'} F)

/-- Normalized transfer and geometric identification with the common rows. -/
def Identifies : Prop := T.B₀.κ y = 1 ∧ T.ForMeasures fun _ _ N =>
  ∃ e : Λ ≃ T.A.faceIndices, ∀ L, Nonempty (LieDescentRow.Identification
    ((N.family (fun _ => T.factor)).W (e L)) (B L))

theorem fibres (h : T.Identifies B) : LieDescentRow.Fibres B (S.classContribution y) := by
  obtain ⟨W, m, N, hm, hJ, hΔ⟩ := T.expansion
  obtain ⟨e, he⟩ := h.2 W m N hm
  have hf := (N.descent S (fun _ => T.factor) T.B₀).fibres y hJ hΔ h.1
  exact hf.reindex e (fun L => Classical.choice (he L))

/-- Each face has an adjoint translation with nontrivial character and
measure-preserving changes of the individual integrals. -/
def Ramified : Prop := T.ForMeasures fun _ _ N =>
  ∀ r, ((N.family (fun _ => T.factor)).W r).Cancels

theorem scaled_fibres (h : T.Ramified) :
    ∃ W : T.A.faceIndices → LieDescentRow.{0,0,0,w',w',k} F,
      LieDescentRow.Fibres W (fun r => (n : ℂ)⁻¹ * S.classContribution y r) ∧
      ∀ L, (W L).Cancels := by
  obtain ⟨W, m, N, hm, hJ, hΔ⟩ := T.expansion
  let C := N.descent S (fun _ => T.factor) T.B₀
  exact ⟨_, C.scaled_fibres y hJ hΔ, fun L => C.scaled_cancels (y,L) (h W m N hm L)⟩

variable (U : ∀ y, TwistPresentation.{v,w,w',k,a,b,d,s} S y)

theorem groups (h : ∀ y, (U y).Identifies B) : LieDescentRow.Groups B (Q.transferTerm q) :=
  S.groups_of_fibres (Q.comparison unitEvaluation.2.2 movingOrder) fun y => (U y).fibres B (h y)

theorem cancellation (h : ∀ y, (U y).Ramified) :
    ∃ (I : Type w') (_ : Fintype I) (W : I → LieDescentRow.{0,0,0,w',w',k} F),
      LieDescentRow.Groups W (Q.transferTerm q) ∧ ∀ p, (W p).Cancels := by
  choose W hf hc using fun y => (U y).scaled_fibres (h y)
  refine ⟨Σ y, (U y).A.faceIndices, inferInstance, fun p => W p.1 p.2, ?_, fun p => hc p.1 p.2⟩
  exact S.groups_sigma (Q.comparison unitEvaluation.2.2 movingOrder) W hf

end TwistPresentation
end Unramified
end Langlands.Endoscopy.Weighted
