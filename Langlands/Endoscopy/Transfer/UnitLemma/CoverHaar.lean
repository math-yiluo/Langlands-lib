import Langlands.Endoscopy.Weighted.CoverReduction
import Langlands.Ngo.Nonstandard.HaarTransport

/-! # Unramified Haar measure on a simply connected derived cover -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Transfer.UnitLemma

open GroupScheme Weighted Weighted.RationalLie Ngo.Nonstandard

universe u

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup

/-- The central product gives the residue count and the normalized local Haar
transport of Waldspurger §5.4, for any compatible central product reduction. -/
def CoverHaarStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G D H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (d : D ⟶ G) (π : H ⟶ D), IsSimplyConnectedDerivedCover d π →
    ∀ (M : LocalFieldIntegralModel F G) (N : LocalFieldIntegralModel F H),
    IsReductive M.group → IsReductive N.group → Nonempty (N.Hom M (π ≫ d)) →
    N.integralPoints = M.integralPoints.comap (rationalPoints.map (π ≫ d)) →
    WaldspurgerGroupBound F G →
    Nonempty (CoverReduction (π ≫ d) M N) ∧ ∀ A : CoverReduction (π ≫ d) M N,
      let q : ℚ := Nat.card 𝓀[F]
      let g := Nat.card (Lie.AffinePoints M.specialFibre 𝓀[F])
      let z := Nat.card (Lie.AffinePoints A.O.specialFibre 𝓀[F])
      let h := Nat.card (Lie.AffinePoints N.specialFibre 𝓀[F])
      g = z * h ∧
      q ^ Module.finrank F (Space G) / g =
        (q ^ Module.finrank F (Space A.Z) / z) * (q ^ Module.finrank F (Space H) / h) ∧
      ∀ dh : Measure (rationalPoints H), dh.IsHaarMeasure →
        (MatchesHaar A.f ((groupHaar A.O).prod dh) (groupHaar M) ↔ dh = groupHaar N)

end Langlands.Endoscopy.Transfer.UnitLemma
