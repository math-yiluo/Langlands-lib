import Langlands.Endoscopy.Weighted.CoverTorusMeasures
import Langlands.Endoscopy.Weighted.StableToralClass
import Langlands.Endoscopy.Weighted.SimplyConnectedOrbits

/-! # Stable Lie orbital sums on a simply connected derived cover -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MulAction
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Transfer.UnitLemma

open GroupScheme Weighted RationalLie CentralProjection SimultaneousTransfer ActionOrbital
open scoped RationalLie

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe v w

/-- The final equality of stable Lie integrals in Waldspurger §5.4,
for any class representatives and the Lie product measure convention. -/
def StableCoverSumStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G D H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (d : D ⟶ G) (π : H ⟶ D), IsSimplyConnectedDerivedCover d π →
    ∀ (M : LocalFieldIntegralModel F G) (N : LocalFieldIntegralModel F H),
    IsReductive M.group → IsReductive N.group → Nonempty (N.Hom M (π ≫ d)) →
    N.integralPoints = M.integralPoints.comap (rationalPoints.map (π ≫ d)) →
    WaldspurgerGroupBound F G →
    ∃ A : CoverReduction (π ≫ d) M N, IsClosedSubgroup A.iz.hom ∧
    ∀ Y : Space G, IsTopNilpotent G Y →
    ∃ (z : Space A.Z) (X : Space H),
      let f := fun W => Lie.targetMapLinear (π ≫ d) F W + Lie.targetMapLinear A.z F z
      f X = Y ∧ IsTopNilpotent H X ∧
      ∀ {I : Type v} {J : Type w} [Fintype I] [Fintype J] (y : I → Space G) (x : J → Space H),
      LieOrbitRepresentatives (rationalPoints G) {V | LieConjugateOver (SeparableClosure F) Y V} y →
      LieOrbitRepresentatives (rationalPoints H) {W | LieConjugateOver (SeparableClosure F) X W} x →
      (∀ i, RegularTorus (y i)) → (∀ r, RegularTorus (x r)) →
      Nonempty (ClassAssignment (⊤ : Subgroup (rationalPoints G)) f y x) ∧
      ∀ (B : ClassAssignment (⊤ : Subgroup (rationalPoints G)) f y x)
        (m : ∀ i, OrbitMeasure (groupHaar M) (stabilizer (rationalPoints G) (y i))),
        let compatible := fun n : ∀ r, OrbitMeasure (groupHaar N) (stabilizer (rationalPoints H) (x r)) =>
          ∀ r, Nonempty (CoverTorusMeasures A (y (B.p r)) (x r) (B.a r) (m (B.p r)).dh (n r).dh)
        (∃ n, compatible n) ∧ ∀ n, compatible n →
          (∀ i, Integrable (orbitFunction (rationalPoints G) (y i) (unitTest (lattice M))) (m i).ν) ∧
          (∀ r, Integrable (orbitFunction (rationalPoints H) (x r) (unitTest (lattice N))) (n r).ν) ∧
          (∑ i, orbitalIntegral (rationalPoints G) (y i) (m i).ν (unitTest (lattice M))) =
            unitTest (lattice A.O) z *
              ∑ r, orbitalIntegral (rationalPoints H) (x r) (n r).ν (unitTest (lattice N))

end Langlands.Endoscopy.Transfer.UnitLemma
