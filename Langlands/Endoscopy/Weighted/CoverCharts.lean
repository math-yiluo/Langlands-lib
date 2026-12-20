import Langlands.Endoscopy.Weighted.CoverLieProjection
import Langlands.Endoscopy.Weighted.CoverEvaluation
import Langlands.GroupScheme.RelativeLevi.OppositeBorelLocalConstruction

/-! # The Lie projection on each covering chart of a connected centralizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology _root_.Topology
open scoped GroupScheme.Lie.FieldLie RationalLie

universe u v w w' k

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A lift to the covering Lie algebra is determined by its image modulo the centre. -/
theorem RationalLie.IsCoverLieProjection.lift_iff
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {i : H ⟶ G} {M : LocalFieldIntegralModel F G} {N : LocalFieldIntegralModel F H}
    {p : Space G →ₗ[F] Space H} (hp : IsCoverLieProjection i M N p)
    (Y : Space G) (Z : Space H) :
    Z = p Y ↔ ∀ V : Space G, ⁅Y - Lie.targetMapLieHom i F Z, V⁆ = 0 := by
  rw [← hp.kernel, map_sub, hp.leftInverse, sub_eq_zero, eq_comm]

variable {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m₀ : M ⟶ G} {T : TwistedLeviModel B U m₀} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}

namespace CentralizerPoint

theorem closed_incl (P : CentralizerPoint T i j) : IsClosedSubgroup P.incl :=
  (IdentityComponent.isClosedSubgroup_identityComponentι P.fixed).comp
    (P.represents.isClosedSubgroup_of_isClosedRepresentable
      (endomorphismFixedSubgroup_isClosedRepresentable _))

theorem bound (P : CentralizerPoint T i j) : WaldspurgerGroupBound F P.D := by
  have hG : IsConnectedReductive G := IsConnectedReductive.of_iso T.ambient.genericIso.symm
    (T.redG.isConnectedReductive_algebraMap F)
  have : Smooth G.X.hom := hG.smooth
  exact T.bound.of_closedSubgroup P.closed_incl

theorem closed_embedding (P : CentralizerPoint T i j) :
    IsClosedEmbedding (rationalPoints.map P.incl) := by
  have : IsClosedImmersion P.incl.hom.hom.left := P.closed_incl
  exact isClosedEmbedding_rationalPointMap F P.incl.hom.hom

end CentralizerPoint

namespace CentralizerCover.TorusModel

open CentralizerArrangement.CoverCells.Heights.Measures
attribute [local instance] centralizerLieRing centralizerLieAlgebra

/-- The chosen model of the cover has the required level and lies over the
centralizer model. The bound descends from the twisted ambient group. -/
theorem exists_projection (D : Cv.TorusModel) (h : CoverLieProjectionStatement.{u}) :
    ∃ p : Space P.D →ₗ[F] Space Cv.cover, IsCoverLieProjection (Cv.πD ≫ Cv.d) C.model D.S p := by
  have : CharZero F := T.charZero
  exact h Cv.d Cv.πD Cv.isCover C.model D.S C.reductive D.reductive ⟨D.hom⟩
    (D.level.trans Cv.level.symm) P.bound

end CentralizerCover.TorusModel

namespace CentralizerArrangement.CoverCells.Heights.Measures

attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra

open Langlands.Endoscopy.Weighted.Unramified
universe a b d e l s

variable {n : ℕ} {J : Fin n → Type s} {Q : InducedRegular.{a,b,d,u,e,l} F}
  {X₀ : Cv.Representatives.{u,v,w,k}} (B₀ : Alignment X₀ (Q := Q) (J := J))
  (y : Fin n) (x : J y) (r : (B₀.R y).R →* rationalPoints P.D) (Y : Space P.D)

/-- The two Levi points have the same image modulo the centre in the
connected centralizer, throughout the rational Levi orbit. -/
def Lifts : Prop :=
  ∀ (g : (B₀.R y).R) (V : Space P.D),
    ⁅r g • Y - Lie.targetMapLieHom (Cv.πD ≫ Cv.d) F
        (Lie.targetMapLieHom Cv.iR F (B₀.incl y ((B₀.R y).pr (g • (B₀.R y).X x)))), V⁆ = 0

variable {D : Cv.TorusModel} {p : Space P.D →ₗ[F] Space Cv.cover}
  (hp : IsCoverLieProjection (Cv.πD ≫ Cv.d) C.model D.S p) (hl : Lifts B₀ y x r Y)
include hp hl

theorem projection_eq (g : (B₀.R y).R) :
    Lie.targetMapLieHom Cv.iR F (B₀.incl y ((B₀.R y).pr (g • (B₀.R y).X x))) = p (r g • Y) :=
  (hp.lift_iff _ _).mpr (hl g)

theorem chart_point (c : (B₀.R y).orbit x) :
    X₀.image (label B₀ y x c) =
      p ((RefinedUnit.rep r (B₀.R y).π ((B₀.R y).X x) c).val⁻¹ • Y) :=
  projected_point B₀ y x r p Y (projection_eq B₀ y x r Y hp hl) c

theorem chart_stabilizer (c : (B₀.R y).orbit x) :
    IsStabilizer (rationalPoints.map (Cv.πD ≫ Cv.d)) (stabilizer (rationalPoints P.D) Y)
      (stabilizer (rationalPoints Cv.cover) (X₀.image (label B₀ y x c)))
      (RefinedUnit.rep r (B₀.R y).π ((B₀.R y).X x) c).val := by
  have : Smooth P.D.X.hom := Cv.isCover.isConnectedReductive.smooth
  exact RefinedUnit.chartStabilizer _ Y p hp.equivariant (hp.injOn Y) _ _
    (chart_point B₀ y x r Y hp hl c)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem chart_discriminant (c : (B₀.R y).orbit x) :
    lieDiscriminantFactor F Y = lieDiscriminantFactor F (X₀.image (label B₀ y x c)) :=
  projected_discriminant B₀ y x r p Y (projection_eq B₀ y x r Y hp hl)
    hp.leftInverse.injective hp.central c

end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
