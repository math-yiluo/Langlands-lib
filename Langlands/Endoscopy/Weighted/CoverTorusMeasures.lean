import Langlands.Endoscopy.Weighted.CoverReduction

/-! # Choosing orbit measures on the derived cover -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer
open scoped GroupScheme.Lie.FieldLie RationalLie

universe u

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace RationalLie

/-- Given the original stabilizer measure, choose the measure on the
covering stabilizer by the conjugated Lie product convention. -/
def CoverTorusMeasuresStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    {i : H ⟶ G} {M : LocalFieldIntegralModel F G} {N : LocalFieldIntegralModel F H}
    (A : CoverReduction i M N), IsConnectedReductive G → IsConnectedReductive H →
    WaldspurgerGroupBound F G →
    ∀ (Y : Space G) (X : Space H), RegularTorus Y → RegularTorus X →
    ∀ (a : rationalPoints G), IsStabilizer (rationalPoints.map i)
      (stabilizer (rationalPoints G) Y) (stabilizer (rationalPoints H) X) a →
    ∀ (dt : Measure (stabilizer (rationalPoints G) Y)), dt.IsHaarMeasure →
    ∃ ds : Measure (stabilizer (rationalPoints H) X),
      ds.IsHaarMeasure ∧ ds.IsMulRightInvariant ∧ Nonempty (CoverTorusMeasures A Y X a dt ds)

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {i : H ⟶ G} {M : LocalFieldIntegralModel F G} {N : LocalFieldIntegralModel F H}

/-- A stabilizer measure with the exponential charts can be completed to
an orbit measure on the cover using the hyperspecial Haar measure. -/
theorem CoverReduction.exists_orbit (A : CoverReduction i M N) (h : CoverTorusMeasuresStatement.{u})
    (hG : IsConnectedReductive G) (hH : IsConnectedReductive H) (hb : WaldspurgerGroupBound F G)
    (Y : Space G) (X : Space H) (hy : RegularTorus Y) (hx : RegularTorus X) (a : rationalPoints G)
    (hs : IsStabilizer (rationalPoints.map i) (stabilizer (rationalPoints G) Y)
      (stabilizer (rationalPoints H) X) a)
    (m : OrbitMeasure (groupHaar M) (stabilizer (rationalPoints G) Y)) :
    ∃ n : OrbitMeasure (groupHaar N) (stabilizer (rationalPoints H) X),
      Nonempty (CoverTorusMeasures A Y X a m.dh n.dh) := by
  obtain ⟨ds, hds, hrs, e⟩ := h A hG hH hb Y X hy hx a hs m.dh m.haar
  obtain ⟨ν, hν⟩ := quotient_exists hH (groupHaar N) X ds
  exact ⟨{ closed := (stabilizerStatement H X).1, dh := ds, ν := ν, compat := hν }, e⟩

end RationalLie
end Langlands.Endoscopy.Weighted
