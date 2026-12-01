import Langlands.Correspondence.Laumon.NearbyCycles

/-!
# Noetherianity of the strict charts

When the strict target ring `R^nr` is a discrete valuation ring, a strict chart `X^nr` which is
locally of finite type and quasi-compact over the strict target trait `S^nr = Spec R^nr` is a
noetherian scheme, and so are its special fibre `X^nr ×_{S^nr} Spec (R^nr/(t))` and the geometric
generic fibre `(X^nr ×_{S^nr} Spec K^nr) ×_{K^nr} Spec Ω_s` of its nearby-cycles model: each is
locally of finite type and quasi-compact over the spectrum of a noetherian ring (`R^nr`, the
residue field `R^nr/(t)`, or the field `Ω_s`), hence locally noetherian
(`AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian`) and quasi-compact.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k] {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- The strict target trait of a discrete valuation ring `R^nr` is noetherian. -/
theorem isNoetherian_endStrictTrait [IsDiscreteValuationRing (endStrictRing k)] :
    IsNoetherian (endStrictTrait k) :=
  inferInstance

variable [LocallyOfFiniteType (strictChartStructure ι f)] [QuasiCompact (strictChartStructure ι f)]

/-- A strict chart locally of finite type and quasi-compact over the strict target trait of a
discrete valuation ring is noetherian. -/
theorem isNoetherian_strictChart [IsDiscreteValuationRing (endStrictRing k)] :
    IsNoetherian (strictChart ι f) :=
  have := isNoetherian_endStrictTrait (k := k)
  have := LocallyOfFiniteType.isLocallyNoetherian (strictChartStructure ι f)
  have := QuasiCompact.compactSpace_of_compactSpace (strictChartStructure ι f)
  AlgebraicGeometry.IsNoetherian.mk

/-- The special fibre `X^nr ×_{S^nr} Spec (R^nr/(t))` of a strict chart locally of finite type
and quasi-compact over the strict target trait of a discrete valuation ring is noetherian. -/
theorem isNoetherian_strictChartSpecial [IsDiscreteValuationRing (endStrictRing k)] :
    IsNoetherian (strictChartSpecial ι f) :=
  have : IsNoetherianRing (strictResidueRing k) := by
    unfold strictResidueRing
    infer_instance
  have := LocallyOfFiniteType.isLocallyNoetherian
    (pullback.snd (strictChartStructure ι f) (strictTraitSpecialPoint k))
  have := QuasiCompact.compactSpace_of_compactSpace
    (pullback.snd (strictChartStructure ι f) (strictTraitSpecialPoint k))
  AlgebraicGeometry.IsNoetherian.mk

/-- The total space of the nearby-cycles model of a strict chart locally of finite type and
quasi-compact over the strict target trait of a discrete valuation ring is noetherian. -/
theorem isNoetherian_traitNearbyModel_total [IsDiscreteValuationRing (endStrictRing k)] :
    IsNoetherian (traitNearbyModel ι f).total :=
  isNoetherian_strictChart ι f

/-- The geometric generic fibre `(X^nr ×_{S^nr} Spec K^nr) ×_{K^nr} Spec Ω_s` of a strict chart
locally of finite type and quasi-compact over the strict target trait is noetherian. -/
theorem isNoetherian_traitNearbyModel_generic :
    IsNoetherian (traitNearbyModel ι f).generic := by
  change IsNoetherian (pullback (strictChartGenericPoint ι f)
    (Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k)))))
  have h₁ : LocallyOfFiniteType (strictChartGenericPoint ι f) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) (IsPullback.of_hasPullback _ _) inferInstance
  have h₂ : QuasiCompact (strictChartGenericPoint ι f) :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) (IsPullback.of_hasPullback _ _) inferInstance
  have h₃ : LocallyOfFiniteType (pullback.snd (strictChartGenericPoint ι f)
      (Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k))))) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) (IsPullback.of_hasPullback _ _) h₁
  have h₄ : QuasiCompact (pullback.snd (strictChartGenericPoint ι f)
      (Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k))))) :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) (IsPullback.of_hasPullback _ _) h₂
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd (strictChartGenericPoint ι f)
      (Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k)))))
  have := QuasiCompact.compactSpace_of_compactSpace (pullback.snd (strictChartGenericPoint ι f)
      (Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k)))))
  exact AlgebraicGeometry.IsNoetherian.mk

end Langlands.Henniart.Laumon
