import Langlands.Correspondence.Laumon.EndConstantExtensionBijective
import Langlands.Correspondence.Laumon.NearbyCycles

/-!
# The nearby-cycles model of a strict chart under an extension of the constants

For a field extension `k → k₁` and charts `f : X ⟶ Spec (endRing k)`,
`f₁ : X₁ ⟶ Spec (endRing k₁)` with a map `g : X₁ ⟶ X` over `Spec (endRingMap k k₁)`, the maps
`endStrictRingMap`, `endUnramifiedMap`, `endClosureMap` and `strictResidueMap` of the strict
target traits induce a morphism of nearby-cycles models from the model of the strict chart over
`k₁` to the model of the strict chart over `k` (`traitNearbyModelExtensionMap`). It commutes with
the Galois automorphisms of `σ` over `k` and `σ₁` over `k₁` whenever `endClosureMap k k₁`
intertwines `σ` and `σ₁`. When `k ⊆ k₁` are finite and the square of `g` and the charts is
Cartesian, its morphisms of total spaces and of geometric generic fibres are isomorphisms.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

section SpecSquare

/-- Commutation of `Spec` of a commutative square of ring homomorphisms. -/
theorem specMap_comp_specMap_of_comp_eq {R S R' S' : Type u} [CommRing R] [CommRing S]
    [CommRing R'] [CommRing S'] {a : R →+* S} {b : S →+* S'} {c : R →+* R'} {d : R' →+* S'}
    (h : b.comp a = d.comp c) :
    Spec.map (CommRingCat.ofHom b) ≫ Spec.map (CommRingCat.ofHom a) =
      Spec.map (CommRingCat.ofHom d) ≫ Spec.map (CommRingCat.ofHom c) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, h]

end SpecSquare

variable {k k₁ : Type u} [Field k] [Field k₁] [Algebra k k₁]

section Model

variable {X X₁ : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))} {f₁ : X₁ ⟶ Spec (.of (endRing k₁))}
  (g : X₁ ⟶ X) (hg : g ≫ f = f₁ ≫ Spec.map (CommRingCat.ofHom (endRingMap k k₁)))

theorem specMap_endStrictRingMap_comp :
    Spec.map (CommRingCat.ofHom (endStrictRingHom k₁)) ≫
        Spec.map (CommRingCat.ofHom (endRingMap k k₁)) =
      Spec.map (CommRingCat.ofHom (endStrictRingMap k k₁)) ≫
        Spec.map (CommRingCat.ofHom (endStrictRingHom k)) :=
  (specMap_comp_specMap_of_comp_eq (endStrictRingMap_comp_endStrictRingHom k k₁)).symm

/-- The map `X₁^nr ⟶ X^nr` of strict charts, `g × Spec (endStrictRingMap k k₁)`. -/
def strictChartExtensionMap : strictChart (endStrictRingHom k₁) f₁ ⟶ strictChart (endStrictRingHom k) f :=
  pullback.map f₁ _ f _ g (Spec.map (CommRingCat.ofHom (endStrictRingMap k k₁)))
    (Spec.map (CommRingCat.ofHom (endRingMap k k₁))) hg.symm specMap_endStrictRingMap_comp

theorem strictChartExtensionMap_projection :
    strictChartExtensionMap g hg ≫ strictChartProjection (endStrictRingHom k) f =
      strictChartProjection (endStrictRingHom k₁) f₁ ≫ g :=
  pullback.lift_fst _ _ _

theorem strictChartExtensionMap_structure :
    strictChartExtensionMap g hg ≫ strictChartStructure (endStrictRingHom k) f =
      strictChartStructure (endStrictRingHom k₁) f₁ ≫
        Spec.map (CommRingCat.ofHom (endStrictRingMap k k₁)) :=
  pullback.lift_snd _ _ _

theorem strictTraitGenericPoint_extension :
    strictTraitGenericPoint k₁ ≫ Spec.map (CommRingCat.ofHom (endStrictRingMap k k₁)) =
      Spec.map (CommRingCat.ofHom (endUnramifiedMap k k₁)) ≫ strictTraitGenericPoint k :=
  specMap_comp_specMap_of_comp_eq (subtype_comp_endStrictRingMap k k₁)

theorem strictTraitSpecialPoint_extension :
    strictTraitSpecialPoint k₁ ≫ Spec.map (CommRingCat.ofHom (endStrictRingMap k k₁)) =
      Spec.map (CommRingCat.ofHom (strictResidueMap k k₁)) ≫ strictTraitSpecialPoint k :=
  (specMap_comp_specMap_of_comp_eq (strictResidueMap_comp_strictResidue k k₁)).symm

/-- The map of the generic fibres over `K₁^nr` and `K^nr`. -/
def strictChartGenericExtensionMap :
    strictChartGeneric (endStrictRingHom k₁) f₁ ⟶ strictChartGeneric (endStrictRingHom k) f :=
  pullback.map _ _ _ _ (strictChartExtensionMap g hg)
    (Spec.map (CommRingCat.ofHom (endUnramifiedMap k k₁)))
    (Spec.map (CommRingCat.ofHom (endStrictRingMap k k₁)))
    (strictChartExtensionMap_structure g hg).symm strictTraitGenericPoint_extension

/-- The map of the special fibres over `R₁^nr/(t)` and `R^nr/(t)`. -/
def strictChartSpecialExtensionMap :
    strictChartSpecial (endStrictRingHom k₁) f₁ ⟶ strictChartSpecial (endStrictRingHom k) f :=
  pullback.map _ _ _ _ (strictChartExtensionMap g hg)
    (Spec.map (CommRingCat.ofHom (strictResidueMap k k₁)))
    (Spec.map (CommRingCat.ofHom (endStrictRingMap k k₁)))
    (strictChartExtensionMap_structure g hg).symm strictTraitSpecialPoint_extension

theorem strictChartGenericExtensionMap_point :
    strictChartGenericExtensionMap g hg ≫ strictChartGenericPoint (endStrictRingHom k) f =
      strictChartGenericPoint (endStrictRingHom k₁) f₁ ≫
        Spec.map (CommRingCat.ofHom (endUnramifiedMap k k₁)) :=
  pullback.lift_snd _ _ _

theorem specMap_algebraMap_endUnramifiedMap :
    Spec.map (CommRingCat.ofHom
        (algebraMap (endUnramifiedField k₁) (endGenericClosure k₁))) ≫
        Spec.map (CommRingCat.ofHom (endUnramifiedMap k k₁)) =
      Spec.map (CommRingCat.ofHom (endClosureMap k k₁)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k))) :=
  specMap_comp_specMap_of_comp_eq (algebraMap_comp_endUnramifiedMap k k₁)

/-- The map of the geometric generic fibres over `Ω₁` and `Ω`. -/
def traitNearbyGenericExtensionMap :
    traitNearbyGeneric (endStrictRingHom k₁) f₁ ⟶ traitNearbyGeneric (endStrictRingHom k) f :=
  pullback.map _ _ _ _ (strictChartGenericExtensionMap g hg)
    (Spec.map (CommRingCat.ofHom (endClosureMap k k₁)))
    (Spec.map (CommRingCat.ofHom (endUnramifiedMap k k₁)))
    (strictChartGenericExtensionMap_point g hg).symm specMap_algebraMap_endUnramifiedMap

theorem traitNearbyGenericExtensionMap_comm :
    traitNearbyGenericExtensionMap g hg ≫ (traitNearbyModel (endStrictRingHom k) f).j =
      (traitNearbyModel (endStrictRingHom k₁) f₁).j ≫ strictChartExtensionMap g hg := by
  change traitNearbyGenericExtensionMap g hg ≫ (pullback.fst _ _ ≫ pullback.fst _ _) =
    (pullback.fst _ _ ≫ pullback.fst _ _) ≫ strictChartExtensionMap g hg
  simp only [traitNearbyGenericExtensionMap, strictChartGenericExtensionMap,
    pullback.lift_fst_assoc, pullback.lift_fst, Category.assoc]

/-- **The morphism of nearby-cycles models** from the strict chart over `k₁` to the strict chart
over `k`. -/
def traitNearbyModelExtensionMap :
    (traitNearbyModel (endStrictRingHom k₁) f₁).Hom (traitNearbyModel (endStrictRingHom k) f)
      (strictChartExtensionMap g hg) (strictChartSpecialExtensionMap g hg) where
  total := strictChartExtensionMap g hg
  generic := traitNearbyGenericExtensionMap g hg
  comm_j := traitNearbyGenericExtensionMap_comm g hg
  comm_i := pullback.lift_fst _ _ _
  comm_ε := traitNearbyGenericExtensionMap_comm g hg

section Iso

variable [Finite k] [Finite k₁]

instance isIso_specMap_endStrictRingMap :
    IsIso (Spec.map (CommRingCat.ofHom (endStrictRingMap k k₁))) :=
  inferInstanceAs (IsIso (Spec.map (endStrictRingEquiv k k₁).toCommRingCatIso.hom))

instance isIso_specMap_endUnramifiedMap :
    IsIso (Spec.map (CommRingCat.ofHom (endUnramifiedMap k k₁))) :=
  inferInstanceAs (IsIso (Spec.map
    (RingEquiv.ofBijective _ (endUnramifiedMap_bijective k k₁)).toCommRingCatIso.hom))

instance isIso_specMap_endClosureMap :
    IsIso (Spec.map (CommRingCat.ofHom (endClosureMap k k₁))) :=
  inferInstanceAs (IsIso (Spec.map (endClosureEquiv k k₁).toCommRingCatIso.hom))

instance isIso_specMap_strictResidueMap :
    IsIso (Spec.map (CommRingCat.ofHom (strictResidueMap k k₁))) :=
  inferInstanceAs (IsIso (Spec.map (strictResidueEquiv k k₁).toCommRingCatIso.hom))

variable {g hg}

/-- If the square of `g` and the charts is Cartesian, the map of strict charts is an
isomorphism: `X₁ ×_{T₁} S₁ = X ×_T T₁ ×_{T₁} S₁ = X ×_T S₁ ≅ X ×_T S`. -/
theorem isIso_strictChartExtensionMap
    (hsq : IsPullback g f₁ f (Spec.map (CommRingCat.ofHom (endRingMap k k₁)))) :
    IsIso (strictChartExtensionMap g hg) := by
  have hout : IsPullback
      (strictChartExtensionMap g hg ≫ strictChartProjection (endStrictRingHom k) f)
      (strictChartStructure (endStrictRingHom k₁) f₁) f
      (Spec.map (CommRingCat.ofHom (endStrictRingMap k k₁)) ≫
        Spec.map (CommRingCat.ofHom (endStrictRingHom k))) := by
    rw [strictChartExtensionMap_projection, ← specMap_endStrictRingMap_comp]
    exact (IsPullback.of_hasPullback f₁ _).paste_horiz hsq
  exact (hout.of_right (strictChartExtensionMap_structure g hg)
    (IsPullback.of_hasPullback _ _)).isIso_fst_of_isIso

/-- If the map of strict charts is an isomorphism, so is the map of geometric generic fibres. -/
theorem isIso_traitNearbyGenericExtensionMap [IsIso (strictChartExtensionMap g hg)] :
    IsIso (traitNearbyGenericExtensionMap g hg) := by
  have : IsIso (strictChartGenericExtensionMap g hg) :=
    pullback.map_isIso _ _ _ _ (strictChartExtensionMap g hg)
      (Spec.map (CommRingCat.ofHom (endUnramifiedMap k k₁)))
      (Spec.map (CommRingCat.ofHom (endStrictRingMap k k₁)))
      (strictChartExtensionMap_structure g hg).symm strictTraitGenericPoint_extension
  exact pullback.map_isIso _ _ _ _ (strictChartGenericExtensionMap g hg)
    (Spec.map (CommRingCat.ofHom (endClosureMap k k₁)))
    (Spec.map (CommRingCat.ofHom (endUnramifiedMap k k₁)))
    (strictChartGenericExtensionMap_point g hg).symm specMap_algebraMap_endUnramifiedMap

end Iso

section Galois

variable (σ : Gal(endGenericClosure k/endField k)) (σ₁ : Gal(endGenericClosure k₁/endField k₁))
  (h : ∀ x, endClosureMap k k₁ (σ x) = σ₁ (endClosureMap k k₁ x))
  (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k)
  (hσ₁ : (strictRingGalois σ₁).comp (endStrictRingHom k₁) = endStrictRingHom k₁)

include h

theorem strictChartGalois_comp_strictChartExtensionMap :
    strictChartGalois f₁ σ₁ hσ₁ ≫ strictChartExtensionMap g hg =
      strictChartExtensionMap g hg ≫ strictChartGalois f σ hσ := by
  apply pullback.hom_ext
  · simp [strictChartGalois, strictChartExtensionMap]
  · simp only [strictChartGalois, strictChartExtensionMap, pullback.map, Category.assoc,
      pullback.lift_snd, pullback.lift_snd_assoc, strictTraitGalois]
    rw [specMap_comp_specMap_of_comp_eq (endStrictRingMap_comp_strictRingGalois σ σ₁ h)]

theorem strictChartGenericGalois_comp_strictChartGenericExtensionMap :
    strictChartGenericGalois f₁ σ₁ hσ₁ ≫ strictChartGenericExtensionMap g hg =
      strictChartGenericExtensionMap g hg ≫ strictChartGenericGalois f σ hσ := by
  apply pullback.hom_ext
  · simp only [strictChartGenericGalois, strictChartGenericExtensionMap, pullback.map,
      Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    rw [(strictChartGalois_comp_strictChartExtensionMap g hg σ σ₁ h hσ hσ₁)]
  · simp only [strictChartGenericGalois, strictChartGenericExtensionMap, pullback.map,
      Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    rw [specMap_comp_specMap_of_comp_eq (endUnramifiedMap_comp_unramifiedGalois σ σ₁ h)]

theorem traitNearbyGenericGalois_comp_traitNearbyGenericExtensionMap :
    traitNearbyGenericGalois f₁ σ₁ hσ₁ ≫ traitNearbyGenericExtensionMap g hg =
      traitNearbyGenericExtensionMap g hg ≫ traitNearbyGenericGalois f σ hσ := by
  apply pullback.hom_ext
  · simp only [traitNearbyGenericGalois, traitNearbyGenericExtensionMap, pullback.map,
      Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    rw [(strictChartGenericGalois_comp_strictChartGenericExtensionMap g hg σ σ₁ h hσ hσ₁)]
  · simp only [traitNearbyGenericGalois, traitNearbyGenericExtensionMap, pullback.map,
      Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    have hr : (endClosureMap k k₁).comp σ.toRingHom = σ₁.toRingHom.comp (endClosureMap k k₁) :=
      RingHom.ext h
    rw [specMap_comp_specMap_of_comp_eq hr]

theorem strictChartSpecialGalois_comp_strictChartSpecialExtensionMap :
    strictChartSpecialGalois f₁ σ₁ hσ₁ ≫ strictChartSpecialExtensionMap g hg =
      strictChartSpecialExtensionMap g hg ≫ strictChartSpecialGalois f σ hσ := by
  apply pullback.hom_ext
  · simp only [strictChartSpecialGalois, strictChartSpecialExtensionMap, pullback.map,
      Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    rw [(strictChartGalois_comp_strictChartExtensionMap g hg σ σ₁ h hσ hσ₁)]
  · simp only [strictChartSpecialGalois, strictChartSpecialExtensionMap, pullback.map,
      Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    rw [specMap_comp_specMap_of_comp_eq (strictResidueMap_comp_strictResidueGalois σ σ₁ h)]

end Galois

end Model

end Langlands.Henniart.Laumon
