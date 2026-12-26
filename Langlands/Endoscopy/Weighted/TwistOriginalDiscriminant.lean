import Langlands.Endoscopy.Weighted.CoverJordanInclusions
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance
import Langlands.GroupScheme.InnerAutomorphismHom

/-! # The original twisted discriminant in a Jordan chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology
open scoped GroupScheme.Lie.FieldLie RationalLie

universe u v w w' k a b d e l s

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace


set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

namespace TwistedLeviModel
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m₀ : M ⟶ G} (T : TwistedLeviModel B U m₀)

/-- The full twisted adjoint differential, in the chart at the given unit. -/
def actionAt (ξ : X) : Space G ≃ₗ[F] Space G :=
  Lie.targetEquiv (adjointAt T.δ ((B.chart U.origin).symm ξ)) F

/-- The twisted square-root discriminant at an arbitrary group point. -/
def discriminantAt (ξ : X) : ℂ := twistedDiscriminantFactor F (T.actionAt ξ)

theorem discriminantAt_conj (g : rationalPoints G) (ξ : X) :
    T.discriminantAt (B.conj g ξ) = T.discriminantAt ξ := by
  have : Smooth G.X.hom := T.isConnectedReductive_ambient.smooth
  obtain ⟨p, rfl⟩ := (B.chart U.origin).surjective ξ
  rw [B.conj_chart, ← T.origin, discriminantAt, discriminantAt, actionAt, actionAt,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact sqrtDiscriminant_conj T.δ g p

end TwistedLeviModel

namespace CentralizerArrangement.CoverCells.Heights.Measures

open Langlands.Endoscopy.Weighted.Unramified ActionOrbital
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m₀ : M ⟶ G} {T : TwistedLeviModel B U m₀} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}
  {X₀ : Cv.Representatives.{u,v,w,k}} {n : ℕ} {J : Fin n → Type s}
  {Q : InducedRegular.{a,b,d,u,e,l} F} {B₀ : Alignment X₀ (Q := Q) (J := J)}
  {q : Q.L.rows.regular} {S : SurvivingClasses Q q J} {y : Fin n} {x : J y}

open CharZeroLocalField
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel

variable {V : TwistedUnit Q.R.space} {E : TwistChart U V} {R : ClassChart B₀ y x}

namespace JordanPointWithInclusions
variable (Y : JordanPointWithInclusions S E R)

theorem at_jordan : T.actionAt Y.δ = Y.action := by
  have h : (B.chart U.origin).symm Y.δ = Y.unip * rationalPoints.map m₀ P.x := by
    rw [Equiv.symm_apply_eq, Y.jordan.factor, CentralizerPoint.point, ← B.mul_left]
    rfl
  rw [TwistedLeviModel.actionAt, h, action, CentralizerPoint.adjoint, adjointAt]
  have he : T.δ ≪≫ G.innerIso (Y.unip * rationalPoints.map m₀ P.x) =
      (T.δ ≪≫ G.innerIso (rationalPoints.map m₀ P.x)) ≪≫ G.innerIso Y.unip := by
    apply Iso.ext
    rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, innerIso_mul_hom, Category.assoc]
  rw [he]

include Y in
/-- Move the original label by the very element of the surviving family
before evaluating the discriminant at the product of Jordan factors. -/
theorem original_discriminant :
    T.discriminantAt (E.space.symm ((Q.sums q).δ (S.label ⟨y,x⟩))) =
      (twistedDiscriminantFactor F Y.action : ℂ) := by
  have he : B.conj (E.ambient.symm (S.g ⟨y,x⟩))
      (E.space.symm ((Q.sums q).δ (S.label ⟨y,x⟩))) = Y.δ := by
    apply E.space.injective
    rw [E.conj, E.ambient.apply_symm_apply, Equiv.apply_symm_apply, S.move, Y.point]
  rw [← T.discriminantAt_conj (E.ambient.symm (S.g ⟨y,x⟩)), he,
    TwistedLeviModel.discriminantAt, Y.at_jordan]

include Y in
theorem original_lie :
    T.discriminantAt (E.space.symm ((Q.sums q).δ (S.label ⟨y,x⟩))) =
      (lieDiscriminantFactor F R.Y : ℂ) := by
  rw [Y.original_discriminant, Y.discriminant]

end JordanPointWithInclusions
end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
