import Langlands.Endoscopy.Weighted.TorusExponential
import Langlands.GroupScheme.Lie.TranslationJordan
import Langlands.GroupScheme.Torus.Maximal

/-! # The toral test on the semisimple part of a Lie element -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison CharZeroLocalField

universe u

/-- The matrix power test is unchanged by passage to the semisimple part
  and is reflected by closed immersions. On a torus containing the semisimple
  part one can apply the character test, with the strict exponential radius. -/
def SemisimpleCharacterStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom],
    (∀ (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom H.X.hom] (k : H ⟶ G),
      IsClosedSubgroup k → ∀ Z, IsTopNilpotent H Z ↔ IsTopNilpotent G (Lie.targetMapLinear k F Z)) ∧
    ∀ X : Additive (lieKernel G F),
      let S := Additive.ofMul (Lie.semisimpleKernel G X.toMul)
      (IsTopNilpotent G X ↔ IsTopNilpotent G S) ∧
      (Smooth G.X.hom → ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G),
        IsMaximalTorus i ∧ ∃ Z : lieKernel T.toGrp F, Lie.targetMap i F Z = S.toMul) ∧
      (LocallyOfFiniteType G.X.hom → WaldspurgerGroupBound F G →
      ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffineHom T.toGrp.X.hom]
        (i : T.toGrp ⟶ G), IsClosedSubgroup i → ∀ Z, Lie.targetMapLinear i F Z = S →
      ∀ (E : Type u) [NormedField E] [CharZero E] [IsUltrametricDist E] [CompleteSpace E]
        [Algebra F E] [FiniteDimensional F E], Continuous (algebraMap F E) →
        IsSplitTorus (baseChanged F E T.toGrp) →
        (IsTopNilpotent G X ↔ ∀ χ, ‖torusDifferential E T χ Z‖ < 1) ∧
        (IsTopNilpotent G X → ∀ χ,
          ‖torusDifferential E T χ Z‖ ^ (residueChar F - 1) < ‖(residueChar F : E)‖))

end Langlands.Endoscopy.Weighted
