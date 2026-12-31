import Langlands.Endoscopy.Weighted.CoverLieProjection
import Langlands.Endoscopy.Weighted.StableToralClass

/-! # Stable classes on the simply connected derived cover -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Transfer.UnitLemma

open GroupScheme Weighted RationalLie
open scoped RationalLie

/-- The affine shift from the covering Lie algebra in Waldspurger §5.4.
The central lattice is tested in the ambient Lie lattice by intersection. -/
def StableCoverClassesStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G D H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (d : D ⟶ G) (π : H ⟶ D), IsSimplyConnectedDerivedCover d π →
    ∀ (M : LocalFieldIntegralModel F G) (N : LocalFieldIntegralModel F H),
    IsReductive M.group → IsReductive N.group → Nonempty (N.Hom M (π ≫ d)) →
    N.integralPoints = M.integralPoints.comap (rationalPoints.map (π ≫ d)) →
    WaldspurgerGroupBound F G →
    ∃ p : Space G →ₗ[F] Space H, IsCoverLieProjection (π ≫ d) M N p ∧
      ∀ Y : Space G,
      let L := Lie.targetMapLinear (π ≫ d) F
      let Z := Y - L (p Y)
      let f := fun X => L X + Z
      Lie.elementCentralizer G Z.toMul = ⊤ ∧ Function.LeftInverse p f ∧
      (∀ (a : rationalPoints H) X, f (a • X) = rationalPoints.map (π ≫ d) a • f X) ∧
      (∀ (K : Type) [Field K] [Algebra F K] [IsAlgClosure F K],
        Set.BijOn f {X | LieConjugateOver K (p Y) X} {V | LieConjugateOver K Y V}) ∧
      ∀ X, IsTopNilpotent G (f X) → IsTopNilpotent H X ∧
        (f X ∈ lattice M ↔ Z ∈ lattice M ∧ X ∈ lattice N)

end Langlands.Endoscopy.Transfer.UnitLemma
