import Langlands.Endoscopy.Weighted.LeviMatchedTransfer
import Langlands.Endoscopy.Weighted.CoveringLevi.PinnedAlignment
import Langlands.Endoscopy.Weighted.ClassDescentProof

/-! # The covering Levi factor at the point of each weighted integral -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.CoveringLevi

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology GeometricLie
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v w w' k a b d s

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

open CentralizerArrangement CentralizerArrangement.CoverCells
open CentralizerArrangement.CoverCells.Heights CentralizerArrangement.CoverCells.Heights.Measures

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
  {q : Q.L.rows.regular} {S : SurvivingClasses Q q J}
  {M₀ : DiagramPinned F (SeparableClosure F)} {Y₀ : Space M₀.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {Δ : PinnedLieTarget M₀ Y₀ T₀}

open CharZeroLocalField
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel
variable {A : CentralizerArrangement.{0,v,w,w'} L} {D : Cv.TorusModel} {Z : A.CoverCells D}
  {W : Z.Heights} {m : ∀ c, OrbitMeasure (groupHaar D.S)
    (stabilizer (rationalPoints Cv.cover) (X₀.image c))}

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000

namespace PinnedAlignment

variable (R : PinnedAlignment S B₀ Δ)

/-- The common rational point in the pinned Lie algebra, before embedding in a face. -/
def point (c : X₀.I) := R.vector (X₀.point c)

def factor (c : X₀.I) := Δ.orbit.rationalFactor (R.point c)

/-- Keep the same classes and maps and compute the twist scalars from the base values. -/
def aligned : Alignment X₀ (Q := Q) (J := J) :=
  { B₀ with κ := fun y => (R.matched y).scalar Δ }

variable (N : W.Measures X₀ m)

abbrev descent := N.descent S (fun _ => R.factor) R.aligned

/-- Recover pinned coordinates on the image of the face embedding. -/
def read (t : A.faceIndices) : ((N.family (fun _ => R.factor)).W t).D.L → Space M₀.group :=
  Function.extend (Z.cell t).lieEmbedding R.vector (fun _ => 0)

theorem read_point (t : A.faceIndices) (c : X₀.I) :
    R.read N t (((N.family (fun _ => R.factor)).W t).D.point c) = R.vector (X₀.point c) :=
  (Z.cell t).lieEmbedding.injective.extend_apply R.vector (fun _ => 0) (X₀.point c)

/-- Compare with the Lie factor evaluated on the point of this very row. -/
theorem compare (y : Fin n) (x : J y) (a : (B₀.R y).orbit x) (t : A.faceIndices) :
    (R.descent N).factor ⟨y,x⟩ * (B₀.ω ((B₀.R y).transporter x a) : ℂ) =
      (R.aligned.κ y : ℂ) * Δ.orbit.rationalFactor
        (R.read N t (((N.family (fun _ => R.factor)).W t).D.point (B₀.index y ⟨x,a⟩))) := by
  rw [R.read_point, B₀.point]
  exact (R.matched y).compare (R.descent N) y t (R.transport y) (R.character y)
    R.restriction R.neutral x a _ (R.compatible y _)

theorem expansion : (R.descent N).FactorExpansion := by
  intro y x a t
  have h := R.compare N y x a t
  rw [R.read_point] at h
  exact h

/-- Conditions for simultaneous comparison of the pinned bases and the two unit lifts. -/
structure Normalization (y : Fin n) where
  roots : Δ.CommonMatch (R.matched y).R
  pin : LieSplitting.PinningChange (R.matched y).E.p Δ.Z.splitting (R.transport y)
  target : Q.L.q q.val ∈ (Q.L.U.target.extension (R.matched y).o').coset
  source : Q.L.P.left (R.matched y).e₀ (R.matched y).η₀ ∈
    (Q.L.U.source.extension (R.matched y).o).coset

theorem scalar_one (y : Fin n) (h : R.Normalization y) (hF : (R.matched y).E.FrobeniusTest) :
    R.aligned.κ y = 1 :=
  (R.matched y).scalar_one (R.transport y) (R.character y) h.roots h.pin h.target h.source hF

variable [∀ y, Fintype (J y)]

theorem term (hJ : (R.descent N).IntegralExpansion) (y : Fin n) (x : J y) :
    (S.index ⟨y,x⟩ : ℂ) * Q.transferTerm q (S.label ⟨y,x⟩) =
      ∑ t, ∑ a : (B₀.R y).orbit x, (R.aligned.κ y : ℂ) *
        ((N.family (fun _ => R.factor)).W t).term (B₀.index y ⟨x,a⟩) :=
  (R.descent N).refined_term hJ (R.expansion N) y x

variable [IsAffineHom M.X.hom] {V : TwistedUnit Q.R.space}

include R in
/-- Construct the quotient measures from the integral comparison. The same
    measures work after the hyperspecial scalar calculation. -/
theorem original (hc : ToralOrbitClosedStatement.{0})
    (hp : CoverLieProjectionStatement.{0}) (hr : CoverReductionStatement.{0})
    (ht : CoverTorusMeasuresStatement.{0}) (h : HasExponentialDecomposition T i j)
    (hq : Q.Comparison) (Z : A.CoverCells D)
    (E : Fin n → TwistChart U V) (B₁ : ∀ y x, ClassChart B₀ y x)
    (Y : ∀ y x, JordanPoint S (E y) (B₁ y x)) (K : ∀ y x, Level (Y y x))
    (hag : ClassChart.Agrees B₁)
    (ev : ∀ y x (O : OrbitPair S (E y) (B₁ y x)), (K y x).Evaluation Z O) :
    ∃ (W : Z.Heights) (m : ∀ c, OrbitMeasure (groupHaar D.S)
        (stabilizer (rationalPoints Cv.cover) (X₀.image c))) (N : W.Measures X₀ m),
      ClassChart.Normalized B₁ m ∧ (R.descent N).IntegralExpansion ∧
      LieDescentRow.Groups (R.descent N).scaled (Q.transferTerm q) ∧
      ((∀ y, R.Normalization y) → (∀ y, (R.matched y).E.FrobeniusTest) →
        LieDescentRow.Groups (N.family (fun _ => R.factor)).W (Q.transferTerm q)) := by
  obtain ⟨W, m, N, hm, hJ⟩ := original_expansion hc hp hr ht h hq Z E B₁ Y K hag ev
  have hj : (R.descent N).IntegralExpansion := hJ (fun _ => R.factor)
  obtain ⟨h₁, h₂⟩ := classDescentStatement (R.descent N) hq hj (R.expansion N)
  exact ⟨W, m, N, hm, hj, h₁, fun H hF => h₂ (fun y => R.scalar_one y (H y) (hF y))⟩

end PinnedAlignment
end Langlands.Endoscopy.Weighted.CoveringLevi
