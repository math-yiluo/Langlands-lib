import Langlands.Endoscopy.Weighted.CoverNormalization

/-! # Existence of the central product reduction for the derived cover -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme RationalLie

universe u v w

namespace RationalLie

/-- The compatible reductive integral models and the prime bound give
one central product reduction, independent of all orbit representatives. -/
def CoverReductionStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G D H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (d : D ⟶ G) (π : H ⟶ D), IsSimplyConnectedDerivedCover d π →
    ∀ (M : LocalFieldIntegralModel F G) (N : LocalFieldIntegralModel F H),
    IsReductive M.group → IsReductive N.group → Nonempty (N.Hom M (π ≫ d)) →
    N.integralPoints = M.integralPoints.comap (rationalPoints.map (π ≫ d)) →
    WaldspurgerGroupBound F G → Nonempty (CoverReduction (π ≫ d) M N)

end RationalLie

namespace CentralizerCover.TorusModel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m : M ⟶ G} {T : TwistedLeviModel B U m} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}

/-- On the connected centralizer we can use the model chosen for the
faces and the bound inherited from the ambient twisted setting. -/
theorem exists_reduction (D : Cv.TorusModel) (h : CoverReductionStatement.{u}) :
    Nonempty (CoverReduction (Cv.πD ≫ Cv.d) C.model D.S) := by
  have : CharZero F := T.charZero
  exact h Cv.d Cv.πD Cv.isCover C.model D.S C.reductive D.reductive ⟨D.hom⟩
    (D.level.trans Cv.level.symm) P.bound

end CentralizerCover.TorusModel
end Langlands.Endoscopy.Weighted
