import Langlands.Endoscopy.Weighted.CoverReduction
import Langlands.Endoscopy.Weighted.CoverLieProjection

/-! # Central torus lattice in the descent of the unit -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Transfer.UnitLemma

open GroupScheme Weighted RationalLie

universe u

/-- A reduction using the closed central torus of the integral model,
with the two hyperspecial Lie tests of Waldspurger §5.4. -/
def StableCenterModelStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G D H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (d : D ⟶ G) (π : H ⟶ D), IsSimplyConnectedDerivedCover d π →
    ∀ (M : LocalFieldIntegralModel F G) (N : LocalFieldIntegralModel F H),
    IsReductive M.group → IsReductive N.group → Nonempty (N.Hom M (π ≫ d)) →
    N.integralPoints = M.integralPoints.comap (rationalPoints.map (π ≫ d)) →
    WaldspurgerGroupBound F G →
    ∃ A : CoverReduction (π ≫ d) M N,
      let C := Lie.targetMapLinear A.z F
      let L := Lie.targetMapLinear (π ≫ d) F
      IsClosedSubgroup A.iz.hom ∧
      (∀ z, z ∈ lattice A.O ↔ C z ∈ lattice M) ∧
      Function.Bijective (fun b : Space A.Z × Space H => L b.2 + C b.1) ∧
      ∀ z X, IsTopNilpotent G (L X + C z) →
        (L X + C z ∈ lattice M ↔ z ∈ lattice A.O ∧ X ∈ lattice N)

end Langlands.Endoscopy.Transfer.UnitLemma
