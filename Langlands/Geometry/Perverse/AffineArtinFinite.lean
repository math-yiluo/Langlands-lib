import WeilConjectures.SixFunctors.Etale.Perverse.AffineDirectImage
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ProperLowerStarIntegralAmplitude

/-! # The affine estimate at a geometric point with finite coefficients -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedCategory
open scoped CategoryTheory.Functor

namespace Langlands.Geometry.Perverse

local instance etaleDerived {T : Scheme.{u}} {R : Type (u + 1)} [CommRing R] :
    HasDerivedCategory.{u + 1} (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} R)) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

local instance proEtaleDerived {T : Scheme.{u}} {R : Type (u + 1)} [CommRing R] :
    HasDerivedCategory.{u + 1} (Sheaf (Scheme.ProEt.topology T) (ModuleCat.{u + 1} R)) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

attribute [local instance 30000] etaleDerived proEtaleDerived

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ]
  {k : Type u} [Field k] [HasInvertibleExponent Λ (Spec (.of k))]
  {X Y : Scheme.{u}} (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a]
  [IsSeparated a] (f : Y ⟶ X) [IsAffineHom f] [LocallyOfFiniteType f]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) (d r : ℕ)
  (hd : topologicalKrullDim Y ≤ (d : ℕ∞))
  (hr : topologicalKrullDim (closure {s.base (IsLocalRing.closedPoint Ω)} : Set X) = r)

include a hd hr in
/-- At a point with closure of dimension `r`, the direct image increases the
ordinary upper bound by at most `d - r`. The difference is taken in `ℤ`. -/
theorem affineArtinEtale
    (K : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (hK : Etale.DerivedCategory.boundedConstructible (ModuleCat.{u + 1} Λ) Y K)
    (b : ℤ) [K.IsLE b] :
    ((Etale.upperStar (ModuleCat.{u + 1} Λ) s).mapDerivedCategory.obj
      ((Etale.lowerStar (ModuleCat.{u + 1} Λ) f).rightDerivedFunctor.obj K)).IsLE
        (b + (↑d - ↑r)) := by
  let Φ := (Etale.lowerStar (ModuleCat.{u + 1} Λ) f).rightDerivedFunctor ⋙
    (Etale.upperStar (ModuleCat.{u + 1} Λ) s).mapDerivedCategory
  refine isLE_obj_of_isLE_of_homologyProperty Φ (↑d - ↑r)
    (Etale.constructibleSheaf (ModuleCat.{u + 1} Λ) Y) ?_ K hK.1 hK.2 b
  intro G hG
  have : Scheme.IsConstructibleSheaf G := hG
  refine (isLE_iff _ _).mpr fun q hq ↦ ?_
  by_contra hz
  have h := Etale.supportEstimate_upperStar_homology_rightDerivedLowerStar a f G s q
    (fun h ↦ hz (h.of_iso
      (((Etale.upperStar (ModuleCat.{u + 1} Λ) s).mapDerivedCategoryHomologyFunctorIso q).app
        ((Etale.lowerStar (ModuleCat.{u + 1} Λ) f).rightDerivedFunctor.obj
          ((singleFunctor _ 0).obj G))).symm))
  obtain ⟨hqd, hdim⟩ := h.2 d ((topologicalKrullDim_subspace_le Y _).trans hd)
  rw [hr] at hdim
  have : r ≤ ((d : ℤ) - q).toNat := by exact_mod_cast hdim
  omega

include a hd hr in
/-- Transport the bound from the étale origin of the complex to the pro-étale
site, comparing pushforward and then pullback separately. -/
theorem affineArtinProEtale
    (K : DerivedCategory (Sheaf (Scheme.ProEt.topology Y) (ModuleCat.{u + 1} Λ)))
    (hK : ProEtale.DerivedCategory.boundedConstructible (ModuleCat.{u + 1} Λ) Y K)
    (b : ℤ) [K.IsLE b] :
    ((ProEtale.upperStar (ModuleCat.{u + 1} Λ) s).mapDerivedCategory.obj
      ((ProEtale.lowerStar (ModuleCat.{u + 1} Λ) f).rightDerivedFunctor.obj K)).IsLE
        (b + (↑d - ↑r)) := by
  obtain ⟨K', hK', ⟨e⟩⟩ := (ProEtale.DerivedCategory.boundedConstructible_iff _ _ _).1 hK
  have : K'.IsLE b := ProEtale.isLE_of_isLE_mapDerivedCategory_comparisonUpperStar
    (TStructure.t.isLE_of_iso e.symm b)
  have := affineArtinEtale a f s d r hd hr K' hK' b
  let M := (Etale.lowerStar (ModuleCat.{u + 1} Λ) f).rightDerivedFunctor.obj K'
  have hb := (ProEtale.comparisonUpperStar (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).isLE_mapDerivedCategory_obj
    ((Etale.upperStar (ModuleCat.{u + 1} Λ) s).mapDerivedCategory.obj M) (b + (↑d - ↑r))
  let e₁ := (ProEtale.lowerStar (ModuleCat.{u + 1} Λ) f).rightDerivedFunctor.mapIso e.symm ≪≫
    ProEtale.rightDerivedLowerStarMapDerivedCategoryObjIso _ f K' hK'.1.1
  let e₂ := Functor.mapDerivedCategoryCompIso (ProEtale.comparisonUpperStar (ModuleCat.{u + 1} Λ) X)
      (ProEtale.upperStar (ModuleCat.{u + 1} Λ) s) ≪≫
    Functor.mapDerivedCategoryNatIso (ProEtale.comparisonUpperStarCompUpperStarIso _ s) ≪≫
    (Functor.mapDerivedCategoryCompIso _ _).symm
  let e₃ := (ProEtale.upperStar (ModuleCat.{u + 1} Λ) s).mapDerivedCategory.mapIso e₁ ≪≫ e₂.app M
  exact ⟨(TStructure.t.le _).prop_of_iso e₃.symm hb.le⟩

end Langlands.Geometry.Perverse
