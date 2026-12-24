import Langlands.Endoscopy.Weighted.LeviIntegralFamily
import Langlands.Endoscopy.Weighted.PinningGenerators
import Langlands.Endoscopy.Weighted.LeviFullReduction

/-! # Absolute normalization at the points of the weighted Lie integrals -/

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

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000

namespace PinnedAlignment

variable (R : PinnedAlignment S B₀ Δ)

/-- Simultaneous comparison of the two Lie splittings on generators and of
    the geometric and dual coordinates with an unramified reference. -/
structure AbsoluteData (y : Fin n) where
  roots : Δ.CommonMatch (R.matched y).R
  generators : LieSplitting.CommonGenerators (R.matched y).E.p Δ.Z.splitting (R.transport y)
  reference : MatchedPinning.Reference F
  realization : (R.matched y).E.Realization
  common : realization.model.bundle = reference.realization.model.bundle

/-- The two extensions are evaluated on the same translate of their
    normalizing origins in character coordinates. -/
def EqualLifts (y : Fin n) : Prop :=
  Q.L.U.target.lift (Q.L.q q.val) = Q.L.U.source.lift (Q.L.P.left (R.matched y).e₀ (R.matched y).η₀)

theorem equalLifts_of_mem (y : Fin n)
    (hδ : Q.L.q q.val ∈ (Q.L.U.target.extension (R.matched y).o').coset)
    (hγ : Q.L.P.left (R.matched y).e₀ (R.matched y).η₀ ∈
      (Q.L.U.source.extension (R.matched y).o).coset) : R.EqualLifts y := by
  unfold EqualLifts
  rw [Q.L.U.target.lift_eq (R.matched y).ho', Q.L.U.source.lift_eq (R.matched y).ho,
    ExtensionData.value_of_mem _ hδ, ExtensionData.value_of_mem _ hγ]

namespace AbsoluteData
variable {R} {y : Fin n} (H₀ : R.AbsoluteData y)

include H₀ in
theorem scalar : R.aligned.κ y = (Q.L.U.target.lift (Q.L.q q.val))⁻¹ *
    Q.L.U.source.lift (Q.L.P.left (R.matched y).e₀ (R.matched y).η₀) := by
  change (R.matched y).scalar Δ = _
  rw [MatchedExpansion.scalar, H₀.roots.base_eq (R.matched y).E (R.transport y)
    ((R.character y).pulls (R.matched y).characters.restriction) H₀.generators.change,
    mul_div_cancel_right, Q.L.U.target.lift_eq (R.matched y).ho',
    Q.L.U.source.lift_eq (R.matched y).ho]
  exact H₀.reference.multiplier H₀.realization H₀.common _ _ _ _
    (R.matched y).characters.restriction

include H₀ in
theorem one_iff : R.aligned.κ y = 1 ↔ R.EqualLifts y := by
  rw [H₀.scalar, inv_mul_eq_one]
  rfl

variable [∀ y, Fintype (J y)] {B₁ : ∀ y x, ClassChart B₀ y x}
  (I : IntegralFamily S B₁ Z)

include H₀ in
theorem compare (h : R.EqualLifts y) (x : J y) (a : (B₀.R y).orbit x) (t : A.faceIndices) :
    (R.descent I.data).factor ⟨y,x⟩ * (B₀.ω ((B₀.R y).transporter x a) : ℂ) =
      Δ.orbit.rationalFactor
        (R.read I.data t (((I.data.family (fun _ => R.factor)).W t).D.point (B₀.index y ⟨x,a⟩))) := by
  rw [R.compare, H₀.one_iff.mpr h, Units.val_one, one_mul]

include H₀ in
theorem sum (h : R.EqualLifts y) :
    letI := Fintype.ofFinite X₀.I
    S.contribution y = ∑ c, R.factor c * I.total c := by
  let _ := Fintype.ofFinite X₀.I
  rw [I.sum_matched R, H₀.one_iff.mpr h, Units.val_one, one_mul]

theorem transferred (all : ∀ y, R.AbsoluteData y) (h : ∀ y, R.EqualLifts y) (hq : Q.Comparison) :
    letI := Fintype.ofFinite X₀.I
    (Q.sums q).transferred = ∑ c, R.factor c * I.total c := by
  let _ := Fintype.ofFinite X₀.I
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr S.pos.ne'
  have hone : ∀ y, (R.aligned.κ y : ℂ) = 1 := fun y => by
    rw [(all y).one_iff.mpr (h y), Units.val_one]
  rw [I.transferred R hq]
  simp only [hone, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, inv_mul_cancel₀ hn, one_mul]

end AbsoluteData
end PinnedAlignment
end Langlands.Endoscopy.Weighted.CoveringLevi
