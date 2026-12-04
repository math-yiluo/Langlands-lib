import Langlands.Correspondence.Laumon.LocalTameFourier
import Langlands.Correspondence.Laumon.EndChartEtale
import Langlands.Correspondence.Laumon.EndRingSimplePoints
import Langlands.Correspondence.Laumon.FourierEndChartPullbacks
import Langlands.Correspondence.Laumon.WeaklyEtaleChartNearbyStalk

/-!
# The local Fourier product as a weakly étale chart of the tame infinity chart

The source uniformizer `t` of the product `T ×_k T'` of end traits gives a map to the affine
line `𝔸¹_{T'}` over the target trait. It is the base change of the weakly étale chart map of
the end trait, and it sends the pair of closed points to the point `(t,s') = (0,s')`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

/-- The uniformizer of the source end trait at `∞`, as a global section. -/
def sourceInfinityUniformizerSection : Γ(Spec (.of (endRing k)), ⊤) :=
  (Scheme.ΓSpecIso (.of (endRing k))).inv (endUniformizer k .infinity)

/-- The map `T ×_k T' ⟶ 𝔸¹_{T'}` given by the source uniformizer `t` over the target trait. -/
def localFourierToTameInfinityChart : localFourierProduct k ⟶ tameInfinityChart k :=
  AffineSpace.homOfVector (localFourierChart k)
    (fun _ => (localFourierSource k).appTop (sourceInfinityUniformizerSection k))

/-- The map to the tame infinity chart lies over the target trait. -/
theorem localFourierToTameInfinityChart_comp :
    localFourierToTameInfinityChart k ≫ tameInfinityProjection k = localFourierChart k :=
  AffineSpace.homOfVector_over _ _

/-- The square formed with the chart map of the source end trait. -/
theorem localFourierToTameInfinityChart_map :
    localFourierToTameInfinityChart k ≫ AffineSpace.map PUnit (endTraitBase k) =
      localFourierSource k ≫ endTraitToChart k .infinity := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc, AffineSpace.map_over, ← Category.assoc,
      localFourierToTameInfinityChart_comp, Category.assoc, endTraitToChart_over]
    exact pullback.condition.symm
  · rintro ⟨⟩
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord,
      localFourierToTameInfinityChart, AffineSpace.homOfVector_appTop_coord,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    exact congrArg (localFourierSource k).appTop
      (endTraitToChart_appTop_lineCoordinate k .infinity).symm

/-- The map to the tame infinity chart is the base change of the chart map of the source end
trait along `𝔸¹_{T'} ⟶ 𝔸¹_k`. -/
theorem isPullback_localFourierToTameInfinityChart :
    IsPullback (localFourierToTameInfinityChart k) (localFourierSource k)
      (AffineSpace.map PUnit (endTraitBase k)) (endTraitToChart k .infinity) := by
  have t := (AffineSpace.isPullback_map (n := PUnit) (endTraitBase k)).flip
  have s : IsPullback (localFourierToTameInfinityChart k ≫ tameInfinityProjection k)
      (localFourierSource k) (endTraitBase k)
      (endTraitToChart k .infinity ≫ (affineLine k ↘ Spec (.of k))) := by
    rw [localFourierToTameInfinityChart_comp, endTraitToChart_over]
    exact (IsPullback.of_hasPullback (endTraitBase k) (endTraitBase k)).flip
  exact IsPullback.of_right s (localFourierToTameInfinityChart_map k) t

/-- The map to the tame infinity chart is weakly étale. -/
instance weaklyEtale_localFourierToTameInfinityChart :
    WeaklyEtale (localFourierToTameInfinityChart k) := by
  have := weaklyEtale_endTraitToChart k .infinity
  exact MorphismProperty.of_isPullback (P := @WeaklyEtale)
    (isPullback_localFourierToTameInfinityChart k).flip this

/-- The pair of closed points maps to the point `(t,s') = (0,s')`. -/
theorem localFourierClosedPoint_comp_toTameInfinityChart :
    localFourierClosedPoint k ≫ localFourierToTameInfinityChart k =
      AffineSpace.homOfVector (Spec.map (CommRingCat.ofHom (endResidue k))) fun _ => 0 := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc, localFourierToTameInfinityChart_comp, localFourierClosedPoint_chart,
      AffineSpace.homOfVector_over]
  · rintro ⟨⟩
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, localFourierToTameInfinityChart,
      AffineSpace.homOfVector_appTop_coord, AffineSpace.homOfVector_appTop_coord,
      ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, localFourierClosedPoint,
      pullback.lift_fst, endClosedPoint, sourceInfinityUniformizerSection, ← CommRingCat.comp_apply,
      ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    simp [endResidue_endUniformizer]

/-- The lift of the pair of closed points maps to the strict point `(0,s')` of the tame infinity
chart. -/
theorem localFourierStrictPoint_comp_toTameInfinityChart :
    localFourierStrictPoint k ≫ strictChartSpecialMap (endStrictRingHom k)
        (localFourierToTameInfinityChart k) (localFourierToTameInfinityChart_comp k) =
      tameInfinityStrictPoint k :=
  (rationalStrictChartPoint_comp_strictChartSpecialMap _ _ _ _).trans
    (rationalStrictChartPoint_congr (localFourierClosedPoint_comp_toTameInfinityChart k) _ _)

end Langlands.Henniart.Laumon
