import Langlands.Endoscopy.Weighted.PinnedCommonMatch
import Langlands.Endoscopy.Weighted.ShiftedCoverTransfer
import Langlands.Endoscopy.Weighted.UnramifiedPinning
import Langlands.Endoscopy.Weighted.CoverLieProjectionProof
import Langlands.Endoscopy.Weighted.CoverReductionProof
import Langlands.Endoscopy.Weighted.CoverAgreement
import Langlands.Endoscopy.Weighted.CoverTorusMeasuresProof
import Langlands.Endoscopy.Weighted.ToralOrbitClosedProof

/-! # Common root normalization at the representatives of the cover integrals -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology GeometricLie
open scoped GroupScheme.Lie.FieldLie RationalLie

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

/-- The same barred point in the common root chart, a change of Lie
    pinning and the two unit cosets of the absolute normalization. -/
structure CommonPinning (y : Fin n) where
  roots : Δ.CommonMatch (R.matched y).R
  pin : LieSplitting.PinningChange (R.matched y).E.p Δ.Z.splitting (R.transport y)
  target : Q.L.q q.val ∈ (Q.L.U.target.extension (R.matched y).o').coset
  source : Q.L.P.left (R.matched y).e₀ (R.matched y).η₀ ∈
    (Q.L.U.source.extension (R.matched y).o).coset

namespace CommonPinning

variable {R} {y : Fin n} (H₁ : R.CommonPinning y)

include H₁

/-- On the two extension cosets the absolute scalar is just the relative
    constant. This computation does not require an unramified torus. -/
theorem relative : (R.aligned.κ y : ℂ) = (R.matched y).E.relative := by
  have hb := H₁.roots.base_eq (R.matched y).E (R.transport y)
    ((R.character y).pulls (R.matched y).characters.restriction) H₁.pin
  have he : R.aligned.κ y = (R.matched y).scalar := by
    change (R.matched y).scalar * (R.matched y).E.orbit.base / Δ.orbit.base = _
    rw [hb, mul_div_cancel_right]
  rw [he]
  exact (R.matched y).E.multiplier_of_mem _ _ _ _ (R.matched y).characters.restriction
    H₁.target H₁.source

theorem one {R₀ : MatchedRoots F} {E₀ : MatchedPinning R₀}
    [Normal F R₀.K] [Algebra R₀.K (SeparableClosure F)] [IsScalarTower F R₀.K (SeparableClosure F)]
    (hF : E₀.UnramifiedData) (he : (R.matched y).E.relative = E₀.relative) :
    R.aligned.κ y = 1 :=
  Units.ext (H₁.relative.trans (he.trans hF.relative_one))

theorem one_at_reference [Normal F (R.matched y).R.K]
    [Algebra (R.matched y).R.K (SeparableClosure F)]
    [IsScalarTower F (R.matched y).R.K (SeparableClosure F)]
    (hF : (R.matched y).E.UnramifiedData) : R.aligned.κ y = 1 :=
  H₁.one hF rfl

end CommonPinning

variable [∀ y, Fintype (J y)] (B₁ : ∀ y x, ClassChart B₀ y x)

/-- A single projection and system of quotient measures on the cover
    serving every class, face and twist of the comparison. -/
structure IntegralFamily (Z : A.CoverCells D) where
  p : Space P.D →ₗ[F] Space Cv.cover
  projection : IsCoverLieProjection (Cv.πD ≫ Cv.d) C.model D.S p
  heights : Z.Heights
  measure : ∀ c, OrbitMeasure (groupHaar D.S)
    (stabilizer (rationalPoints Cv.cover) (X₀.image c))
  data : heights.Measures X₀ measure
  normalized : ClassChart.Normalized B₁ measure
  integral : (R.descent data).IntegralExpansion

variable {V : TwistedUnit Q.R.space}

theorem integralFamily [IsAffineHom M.X.hom]
    (h : HasExponentialDecomposition T i j) (hq : Q.Comparison) (Z : A.CoverCells D)
    (E : Fin n → TwistChart U V) (Y : ∀ y x, JordanPoint S (E y) (B₁ y x))
    (K : ∀ y x, Level (Y y x)) (hm : ∀ y x, CompactUnit (B₁ y x).orbit.dh)
    (ev : ∀ y x (O : OrbitPair S (E y) (B₁ y x)), (K y x).Evaluation Z O) :
    Nonempty (R.IntegralFamily B₁ Z) := by
  obtain ⟨p, hp⟩ := D.exists_projection coverLieProjection
  have ha := ClassChart.agrees_of_standard D coverLieProjection B₁ hm
  obtain ⟨W, m, N, hn, hJ⟩ := original_expansion toralOrbitClosed coverLieProjection
    coverReduction_proof coverTorusMeasures h hq Z E B₁ Y K ha ev
  exact ⟨⟨p, hp, W, m, N, hn, hJ (fun _ => R.factor)⟩⟩

namespace IntegralFamily

variable {R B₁} (I : R.IntegralFamily B₁ Z)

/-- The factor, the vector of integration and the projected original
    class use one and the same representative of the orbit index. -/
theorem at_representative (y : Fin n) (x : J y) (c : (B₀.R y).orbit x) (t : A.faceIndices) :
    let a := scOrbitTransporter (B₀.R y).π ((B₀.R y).X x) c
    let Y := R.vector (B₀.incl y (a⁻¹ • (B₀.R y).pr ((B₀.R y).X x)))
    let k := B₀.index y ⟨x,c⟩
    X₀.image k = I.p (((B₁ y x).r a)⁻¹ • (B₁ y x).Y) ∧
    (R.comparison I.data).read t (((I.data.family (fun _ => R.factor)).W t).D.point k) = Y ∧
    (R.descent I.data).factor ⟨y,x⟩ * (B₀.ω ((B₀.R y).incl a) : ℂ) =
      (R.aligned.κ y : ℂ) * Δ.orbit.rationalFactor Y := by
  refine ⟨?_, ?_, ?_⟩
  · exact chart_point B₀ y x (B₁ y x).r (B₁ y x).Y I.projection (B₁ y x).lifts c
  · rw [R.read_point, B₀.point]
    rfl
  · exact (R.comparison I.data).pointwise y x c

theorem term (y : Fin n) (x : J y) :
    (S.index ⟨y,x⟩ : ℂ) * Q.transferTerm q (S.label ⟨y,x⟩) =
      ∑ t, ∑ c : (B₀.R y).orbit x,
        (R.aligned.κ y : ℂ) * ((I.data.family (fun _ => R.factor)).W t).term
          (B₀.index y ⟨x,c⟩) :=
  (R.descent I.data).refined_term I.integral (R.expansion I.data) y x

variable {R₀ : MatchedRoots F} {E₀ : MatchedPinning R₀}
  [Normal F R₀.K] [Algebra R₀.K (SeparableClosure F)] [IsScalarTower F R₀.K (SeparableClosure F)]

theorem normalized_factor (hF : E₀.UnramifiedData) (y : Fin n) (H₁ : R.CommonPinning y)
    (he : (R.matched y).E.relative = E₀.relative) (x : J y) (c : (B₀.R y).orbit x)
    (t : A.faceIndices) :
    (R.descent I.data).factor ⟨y,x⟩ * (B₀.ω ((B₀.R y).transporter x c) : ℂ) =
      Δ.orbit.rationalFactor ((R.comparison I.data).read t
        (((I.data.family (fun _ => R.factor)).W t).D.point (B₀.index y ⟨x,c⟩))) := by
  obtain ⟨_, hY, h⟩ := I.at_representative y x c t
  rw [H₁.one hF he, Units.val_one, one_mul, ← hY] at h
  exact h

theorem normalized_groups (hq : Q.Comparison) (hF : E₀.UnramifiedData)
    (H₁ : ∀ y, R.CommonPinning y) (he : ∀ y, (R.matched y).E.relative = E₀.relative) :
    LieDescentRow.Groups (I.data.family (fun _ => R.factor)).W (Q.transferTerm q) :=
  (classDescentStatement (R.descent I.data) hq I.integral (R.expansion I.data)).2
    (fun y => (H₁ y).one hF (he y))

end IntegralFamily
end PinnedAlignment
end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
