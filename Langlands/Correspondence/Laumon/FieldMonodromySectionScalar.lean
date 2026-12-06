import Langlands.Correspondence.Laumon.FieldMonodromyArtinSchreier

/-!
# Field monodromy acting by a scalar on global sections

Let `G` be a lisse `ℓ`-adic sheaf on `Spec K`, `Ω` a separable closure of `K` and `σ ∈ Gal(Ω/K)`.
If `σ` acts on the stalk of `G` at the geometric point `fieldGeometricPoint K Ω` by a scalar
`c ∈ ℚ̄_ℓ` (`fieldMonodromy ℓ K Ω G σ v = c • v` for all `v`), then pulling a global section
`w : 𝟙 ⟶ x^* M` of the pullback of the condensed model `M` of `G` back along
`Spec σ̄ = fieldGaloisSpecIso σ` multiplies it by `c`: `upperStarSectionMap_fieldGaloisSpecIso_eq`.
This is the description of sheaves on `Spec K` by Galois modules, Laumon (1987), (2.1.2), read on
global sections of module objects.

The proof passes through `ℓ`-adic sections:

* `exists_condensedSectionOfAdicSection_eq`: every global section of the pullback of the
  condensed model comes from an `ℓ`-adic section;
* `adicUpperStarSectionMap_eq_smul_comp`: if the Galois action on the global sections of `x^* H`
  is the multiplication by `c`, pulling an `ℓ`-adic section back along `σ` multiplies it by `c`;
* `upperStarSectionMap_eq_comp_of_smul`: the same for condensed sections, with the
  multiplication by `c` carried to the unit of module objects;
* `adicSmul_algebraicClosure_eq_scalarEndRingHom`: on `Spec (AlgebraicClosure Ω)` this carried
  multiplication is `scalarEndRingHom ℓ _ c`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.ProEtale
open scoped CategoryTheory.Obj AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

attribute [-instance] InternalAbelianSheafModule.comparison_essentiallySmall
  CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
  ModuleRingedComparison.internalPullMonoidal

namespace Langlands.Henniart.Laumon

variable {ℓ : ℕ} [Fact ℓ.Prime] {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
  [IsSepClosure K Ω]

/-- Every global section of the pullback of the condensed model comes from an `ℓ`-adic section. -/
theorem exists_condensedSectionOfAdicSection_eq {S T : Scheme.{u}} (x : S ⟶ T)
    (H : AdicSheaf ℓ T)
    (w : 𝟙ₘ ⟶ (CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) x).obj
      ((adicSheafEquivCondensedMod ℓ T).functor.obj H)) :
    ∃ β, condensedSectionOfAdicSection x H β = w := by
  refine ⟨(adicSheafEquivCondensedMod ℓ S).functor.preimage
    ((adicSheafEquivCondensedModTensorUnitIso ℓ S).hom ≫ w ≫
      (adicUpperStarCompCondensedModIso ℓ x).inv.app H), ?_⟩
  rw [condensedSectionOfAdicSection, Functor.map_preimage]
  simp only [Category.assoc, Iso.inv_hom_id_app, Iso.inv_hom_id_assoc]
  exact Category.comp_id w

/-- If the Galois action on the global sections of `x^* H` is multiplication by `c`, then pulling
back an `ℓ`-adic section along `σ` multiplies it by `c`. -/
theorem adicUpperStarSectionMap_eq_smul_comp {S X : Scheme.{u}} (σ : S ⟶ S) (x : S ⟶ X)
    (h : σ ≫ x = x) (H : AdicSheaf ℓ X) (c : PadicAlgCl ℓ)
    (hc : ∀ v, ((WeilCoefficients.toModuleCat ℓ).map (galoisGlobalSections σ x h H)).hom v =
      c • v)
    (β : AdicSheaf.unit ℓ S ⟶ (x)^*ᵃ[ℓ].obj H) :
    adicUpperStarSectionMap σ x h H β = AdicSheaf.smul (ULift.up c) _ ≫ β := by
  apply (bijective_globalSectionOfModHom _).1
  rw [← galoisGlobalSections_globalSectionOfModHom, AdicSheaf.smul_comp]
  exact (hc (globalSectionOfModHom β)).trans (adicGlobalSectionOfHom_comp_smul β c).symm

/-- If the Galois action on the global sections of `x^* H` is multiplication by `c`, then pulling
back a global section `w` of the pullback of the condensed model of `H` along `σ` multiplies it by
the endomorphism `s` of the unit that is the condensed image of the multiplication by `c` on the
unit of `ℓ`-adic sheaves. -/
theorem upperStarSectionMap_eq_comp_of_smul {S T : Scheme.{u}} (σ : S ⟶ S) (x : S ⟶ T)
    (h : σ ≫ x = x) (H : AdicSheaf ℓ T) (c : PadicAlgCl ℓ)
    (hc : ∀ v, ((WeilCoefficients.toModuleCat ℓ).map (galoisGlobalSections σ x h H)).hom v =
      c • v)
    (s : (𝟙ₘ : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology S) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) S)) ⟶ 𝟙ₘ)
    (hs : (adicSheafEquivCondensedModTensorUnitIso ℓ S).inv ≫
        (adicSheafEquivCondensedMod ℓ S).functor.map
          (AdicSheaf.smul (ULift.up c) (AdicSheaf.unit ℓ S)) ≫
        (adicSheafEquivCondensedModTensorUnitIso ℓ S).hom = s)
    (w : 𝟙ₘ ⟶ (CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) x).obj
      ((adicSheafEquivCondensedMod ℓ T).functor.obj H)) :
    CondensedRing.upperStarSectionMap (Profinite.padicAlgClRingObj ℓ) σ h _ w = s ≫ w := by
  obtain ⟨β, rfl⟩ := exists_condensedSectionOfAdicSection_eq x H w
  rw [← condensedSectionOfAdicSection_adicUpperStarSectionMap,
    adicUpperStarSectionMap_eq_smul_comp σ x h H c hc β, ← hs, condensedSectionOfAdicSection,
    condensedSectionOfAdicSection, Functor.map_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The condensed image of the multiplication by `c` on the unit of `ℓ`-adic sheaves on the
spectrum of `Ω̄ = AlgebraicClosure Ω` is the action `scalarEndRingHom` of `c` on the unit. This is
the package lemma `adicSheafEquivCondensedModTensorUnitIso_inv_comp_map_smul_comp_hom`, stated
for the ring structure of `AlgebraicClosure Ω` used by `fieldGeometricPoint`. -/
theorem adicSmul_algebraicClosure_eq_scalarEndRingHom (c : PadicAlgCl ℓ) :
    (adicSheafEquivCondensedModTensorUnitIso ℓ (Spec (.of (AlgebraicClosure Ω)))).inv ≫
        (adicSheafEquivCondensedMod ℓ (Spec (.of (AlgebraicClosure Ω)))).functor.map
          (AdicSheaf.smul (ULift.up c) (AdicSheaf.unit ℓ (Spec (.of (AlgebraicClosure Ω))))) ≫
        (adicSheafEquivCondensedModTensorUnitIso ℓ (Spec (.of (AlgebraicClosure Ω)))).hom =
      (CondensedRing.scalarEndRingHom ℓ (Spec (.of (AlgebraicClosure Ω))) c).asHom :=
  adicSheafEquivCondensedModTensorUnitIso_inv_comp_map_smul_comp_hom (AlgebraicClosure Ω) c

/-- **Field monodromy acting by a scalar acts by the scalar on sections.** If `σ` acts on the
stalk of the lisse sheaf `G` at `fieldGeometricPoint K Ω` by the scalar `c`, then pulling a global
section `w` of the pullback of the condensed model of `G` to `Spec Ω̄` back along
`Spec σ̄ = fieldGaloisSpecIso σ` multiplies it by `c`. -/
theorem upperStarSectionMap_fieldGaloisSpecIso_eq (G : LisseSheaf ℓ (Spec (.of K)))
    (σ : Gal(Ω/K)) (c : PadicAlgCl ℓ) (hc : ∀ v, fieldMonodromy ℓ K Ω G σ v = c • v)
    (w : 𝟙ₘ ⟶ (CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ)
      (fieldGeometricPoint K Ω)).obj ((adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.obj
        G.obj)) :
    CondensedRing.upperStarSectionMap (Profinite.padicAlgClRingObj ℓ) (fieldGaloisSpecIso σ).hom
        (fieldGaloisSpecIso_over σ) _ w =
      (CondensedRing.scalarEndRingHom ℓ (Spec (.of (AlgebraicClosure Ω))) c).asHom ≫ w :=
  upperStarSectionMap_eq_comp_of_smul _ _ (fieldGaloisSpecIso_over σ) G.obj c
    (fun v ↦ (LinearMap.congr_fun (fieldMonodromy_eq_galoisGlobalSections G σ) v).symm.trans
      (hc v)) _ (adicSmul_algebraicClosure_eq_scalarEndRingHom c) w

end Langlands.Henniart.Laumon
