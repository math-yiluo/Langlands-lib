import Langlands.Correspondence.Laumon.CoefficientSectionsDetection
import Langlands.Correspondence.Laumon.StrictlyHenselianCondensedHom
import Langlands.Correspondence.Laumon.StrictNearbyStalkRestriction
import Langlands.CategoryTheory.MapBijectivity
import WeilConjectures.AlgebraicGeometry.Sites.StrictHenselizationFunctoriality

/-!
# The strict-local nearby-stalk formula for finite coefficients

Let `T` be a finite discrete commutative ring and `Λ = T̲` its condensed coefficient ring. Let
`x : Spec F ⟶ X^nr_s` be a geometric point of the special fibre of the chart `X^nr` over the
strict target trait, `i : X^nr_s ⟶ X^nr` the projection of the special fibre,
`Z = X^nr_(x)` the strict localization of `X^nr` at the geometric point `x ≫ i`,
`U = Z ×_{X^nr} X^nr_η̄` the strict-local geometric generic fibre, `a : U ⟶ Z` its projection to
`Z`, `s : Spec F ⟶ Z` the closed point and `K` the restriction to `U` of a complex `B` on `X`.
Here `X^nr_η̄ = (X^nr ×_{S^nr} Spec K^nr) ×_{K^nr} Spec Ω_s` is the geometric generic fibre, and
its projection `j : X^nr_η̄ ⟶ X^nr`, induced by the factorization
`Spec Ω_s ⟶ Spec K^nr ⟶ S^nr`, is the composite of the base changes of these two maps.
This file proves `Langlands.Henniart.Laumon.StrictNearbyStalkFormulaStatement`
(`Langlands.Henniart.Laumon.strictNearbyStalkFormula`): when the image of `B` under the
finite-coefficient equivalence `Φ` is bounded below of étale origin, the restriction
`strictNearbyStalkRestriction` (`Langlands.Henniart.Laumon.isIso_strictNearbyStalkRestriction`)
and the germ map `strictLocalNearbyGermMap : RΓ(U, K) ⟶ RΓ(Spec F, Ls^* Ra_* K)`
(`Langlands.Henniart.Laumon.isIso_strictLocalNearbyGermMap`) are isomorphisms.

The germ map is the derived coefficient sections `RG(φ)` of a morphism
`φ : Rπ_{U*} K ⟶ Rπ_{F*} Ls^* Ra_* K` over `Spec ℤ`. It is invertible as soon as post-composition
with `φ` is bijective on morphisms from the shifted regular module `Λ[0]⟦m⟧`
(`Langlands.Henniart.Laumon.isIso_condensedRingCoefficientSections_rightDerivedFunctor_map`), and by
adjunction this post-composition is the pullback `Ls^*` on morphisms
`Lπ_Z^*(Λ[0]⟦m⟧) ⟶ Ra_* K` (`Langlands.CategoryTheory.bijective_comp_homEquiv_iff`); see
`Langlands.Henniart.Laumon.isIso_strictLocalNearbyGermMap_of_bijective`. After moving the shift to
the target, this pullback is bijective because `Z` is the spectrum of a strictly henselian local
ring, `s` factors through its closed geometric point
(`Langlands.Henniart.Laumon.exists_comp_closedGeometricPoint_eq_strictLocalClosedPoint`) and
`Ra_* K` is of étale origin, `a` being affine
(`Langlands.Henniart.Laumon.bijective_leftDerivedUpperStar_map_regularSpecZ`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T] [DiscreteTopology T]
  [Finite T] {k : Type u} [Field k]
  {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}
  {F : Type u} [Field F] [IsSepClosed F] (x : Spec (.of F) ⟶ strictChartSpecial ι f)
  (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (condensedRingObj (Profinite.continuousMapRingObj T) X)))

/-- The germ map is invertible as soon as the pullback along the closed point is bijective on
morphisms from the shifted pullbacks of the regular module of `Spec ℤ` to the direct image from
the strict-local generic fibre. -/
theorem isIso_strictLocalNearbyGermMap_of_bijective
    (h : ∀ m : ℤ, Function.Bijective
      (L((strictLocalClosedPoint x)^*⟦Profinite.continuousMapRingObj T⟧).map :
        (L((toSpecZ (Scheme.strictLocalization (strictChartPoint ι f x)))^*⟦
            Profinite.continuousMapRingObj T⟧).obj
            ((shiftFunctor _ m).obj ((DerivedCategory.singleFunctor _ 0).obj
              ((finiteCoefficientModEquivalence specZ T).inverse.obj
                ((constantSheaf (Scheme.ProEt.topology specZ)
                  (ModuleCat.{u + 1} (ULift.{u + 1} T))).obj
                  (ModuleCat.of (ULift.{u + 1} T) (ULift.{u + 1} T)))))) ⟶
          R((strictLocalGenericInclusion x)_*⟦Profinite.continuousMapRingObj T⟧).obj
            (strictLocalGenericInput (Profinite.continuousMapRingObj T) x B)) → _)) :
    IsIso (strictLocalNearbyGermMap (Profinite.continuousMapRingObj T) x B) := by
  dsimp only [strictLocalNearbyGermMap]
  apply isIso_condensedRingCoefficientSections_rightDerivedFunctor_map T specZ
  intro n
  rw [Langlands.CategoryTheory.bijective_comp_shift_iff]
  exact (Langlands.CategoryTheory.bijective_comp_homEquiv_iff
    (derivedUpperStarLowerStarAdjunction (Profinite.continuousMapRingObj T)
      (toSpecZ (strictLocalGenericFibre ι f x)))
    (derivedUpperStarLowerStarAdjunction (Profinite.continuousMapRingObj T)
      (strictLocalGenericInclusion x))
    (derivedUpperStarLowerStarAdjunction (Profinite.continuousMapRingObj T)
      (toSpecZ (Spec (.of F))))
    _ _ (leftDerivedUpperStarCompOfEq (Profinite.continuousMapRingObj T)
      (comp_toSpecZ (strictLocalGenericInclusion x)))
    (leftDerivedUpperStarCompOfEq (Profinite.continuousMapRingObj T)
      (comp_toSpecZ (strictLocalClosedPoint x)))
    (strictLocalGenericInput (Profinite.continuousMapRingObj T) x B) _).2 (h (-n))

/-- The closed point of the strict localization factors through the closed geometric point of the
spectrum of the strict henselization. -/
lemma exists_comp_closedGeometricPoint_eq_strictLocalClosedPoint :
    ∃ g : Spec (.of F) ⟶ Spec (.of (IsLocalRing.ResidueField
        ↑(Scheme.strictHenselization (strictChartPoint ι f x)))),
      g ≫ Scheme.closedGeometricPoint _ = strictLocalClosedPoint x := by
  have : IsLocalHom (Scheme.strictHenselizationEval (strictChartPoint ι f x)).hom :=
    ⟨fun a ha ↦ (Scheme.isUnit_iff_strictHenselizationEval_ne_zero a).2 ha.ne_zero⟩
  refine ⟨Spec.map (CommRingCat.ofHom (IsLocalRing.ResidueField.lift
    (Scheme.strictHenselizationEval (strictChartPoint ι f x)).hom)), ?_⟩
  rw [← Spec.map_comp]
  congr 1

/-- **The germ map is invertible** for bounded below complexes of étale origin. -/
theorem isIso_strictLocalNearbyGermMap
    (hB : DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} (ULift.{u + 1} T)) _
      ((finiteCoefficientDerivedEquivalence _ T).functor.obj B)) :
    IsIso (strictLocalNearbyGermMap (Profinite.continuousMapRingObj T) x B) := by
  have hK := plusEtaleOrigin_finiteCoefficientDerivedEquivalence_leftDerivedUpperStar_obj T
    (strictLocalGenericFibreMap ι f x)
    (plusEtaleOrigin_finiteCoefficientDerivedEquivalence_leftDerivedUpperStar_obj T
      (strictChartProjection ι f) hB)
  have : IsAffineHom (strictLocalGenericInclusion (ι := ι) (f := f) x) := by
    dsimp only [strictLocalGenericInclusion, traitNearbyModel, NearbyCyclesModel.galoisLayer,
      strictChartModel]
    have := isAffineHom_isStableUnderBaseChange
    have h₁ : IsAffineHom (pullback.fst (strictChartStructure ι f) (strictTraitGenericPoint k)) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
        (IsPullback.of_hasPullback _ _).flip (isAffineHom_of_isAffine _)
    have h₂ : IsAffineHom (pullback.fst (strictChartGenericPoint ι f)
        (Spec.map (CommRingCat.ofHom
          (algebraMap (endUnramifiedField k) (endGenericClosure k))))) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
        (IsPullback.of_hasPullback _ _).flip (isAffineHom_of_isAffine _)
    have h₃ : IsAffineHom (pullback.fst (strictChartGenericPoint ι f)
          (Spec.map (CommRingCat.ofHom
            (algebraMap (endUnramifiedField k) (endGenericClosure k)))) ≫
        pullback.fst (strictChartStructure ι f) (strictTraitGenericPoint k)) := inferInstance
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback _ _).flip h₃
  have hM := plusEtaleOrigin_finiteCoefficientDerivedEquivalence_rightDerivedLowerStar_obj T
    (strictLocalGenericInclusion x) hK
  obtain ⟨g, hg⟩ := exists_comp_closedGeometricPoint_eq_strictLocalClosedPoint x
  have hs : ∀ G, IsIso (Etale.globalSectionsUpperStarMap (ModuleCat.{u + 1} (ULift.{u + 1} T))
      (strictLocalClosedPoint x) G) := by
    intro G
    rw [← hg]
    exact Etale.isIso_globalSectionsUpperStarMap_comp_closedGeometricPoint _ g G
  have : IsStrictlyHenselianLocalRing ↑(Scheme.strictHenselization (strictChartPoint ι f x)) :=
    inferInstance
  refine isIso_strictLocalNearbyGermMap_of_bijective T x B (fun m ↦ ?_)
  refine (Langlands.CategoryTheory.bijective_map_iff_of_iso _
    ((L((toSpecZ (Scheme.strictLocalization (strictChartPoint ι f x)))^*⟦
      Profinite.continuousMapRingObj T⟧).commShiftIso m).app _) (Iso.refl _)).2 ?_
  refine (Langlands.CategoryTheory.bijective_map_shift_left_iff _ _ _ m).2 ?_
  exact @bijective_leftDerivedUpperStar_map_regularSpecZ T _ _ _ _ _ _ _ this _ _ _
    (strictLocalClosedPoint x) hs _
    ((DerivedCategory.plusEtaleOrigin _ _).prop_of_iso
      (((finiteCoefficientModEquivalence _ T).functor.mapDerivedCategory.commShiftIso
        (-m)).app _).symm
      ((DerivedCategory.plusEtaleOrigin _ _).le_shift (-m) _ hM))

/-- **The strict-local nearby-stalk formula for finite coefficients.** -/
theorem strictNearbyStalkFormula : StrictNearbyStalkFormulaStatement.{u} := by
  intro T _ _ _ _ _ k _ _ _ A _ ι X f B hB F _ _ x
  exact ⟨isIso_strictNearbyStalkRestriction _ x B, isIso_strictLocalNearbyGermMap T x B hB⟩

end Langlands.Henniart.Laumon
