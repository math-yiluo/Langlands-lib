import Langlands.Geometry.LambdaAdicWeilSheafInputs

/-!
# The stalk Frobenius of a Weil sheaf in the two models of `ℓ`-adic sheaves

The package has two models of `ℓ`-adic sheaves on a scheme: `AdicSheaf`, and module objects over
the condensed ring `ℚ̲̄_ℓ`, related by `adicSheafEquivCondensedMod`. A morphism
`v : ℚ̄_ℓ ⟶ s^* A` of `ℓ`-adic sheaves gives a global section `condensedSectionOfAdicSection s A v`
of the pullback of the module object of `A`, and a global section `stalkSection v` of the
pullback of the underlying sheaf of `A`.

## Main results

- `condensedSectionOfAdicSection_frobenius`: for `σ ≫ s = s ≫ e` with `e` an automorphism and
  `φ : (e⁻¹)_* A ⟶ B`, the condensed section of the pullback of `v` along `σ` followed by
  `s^*` of `e^* A ≅ (e⁻¹)_* A ⟶ B` is the pullback along `σ` of the condensed section of `v`
  (`upperStarSectionMap`) followed by the same composite in the module model;
  `condensedSectionOfAdicSection_frobenius_of_eq` states it for a module object equal to that
  of `A`.
- `stalkElement`, `bijective_stalkElement`: the morphisms `ℚ̄_ℓ ⟶ s^* G` are the global sections
  of `s^* G`, as a `ℚ̄_ℓ`-linear bijection.
- `stalkAt_frobenius_stalkSection`: the Frobenius of the package's stalk `F.stalkAt s m` of a
  Weil sheaf `F` sends `stalkSection v` to the section of the pullback of `v` along `σᵐ`
  followed by `s^*` of `(Frᵐ)^* F ≅ (Fr⁻ᵐ)_* F ≅ F`.
-/

noncomputable section

namespace Langlands.Geometry.LambdaAdicWeilSheaf

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry.ProEtale _root_.AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true


section Transfer

variable {l : ℕ} [Fact l.Prime]

/-- The condensed section of an adic section followed by a composition isomorphism of
pullbacks. -/
theorem condensedSectionOfAdicSection_comp_adicUpperStarComp_hom {S T R : Scheme.{u}}
    (s : S ⟶ T) (f : T ⟶ R) (A : AdicSheaf l R)
    (w : AdicSheaf.unit l S ⟶ (s ≫ f)^*ᵃ[l].obj A) :
    condensedSectionOfAdicSection s ((f)^*ᵃ[l].obj A) (w ≫ (adicUpperStarComp l s f).hom.app A) =
      condensedSectionOfAdicSection (s ≫ f) A w ≫
        (CondensedRing.upperStarComp (Profinite.padicAlgClRingObj l) s f).hom.app
          ((adicSheafEquivCondensedMod l R).functor.obj A) ≫
        (CondensedRing.upperStar (Profinite.padicAlgClRingObj l) s).map
          ((adicUpperStarCompCondensedModIso l f).inv.app A) := by
  have h := map_adicUpperStarComp_inv_app_comp_adicUpperStarCompCondensedModIso_hom_app s f A
  have hm := ((CondensedRing.upperStar (Profinite.padicAlgClRingObj l) s).mapIso
    ((adicUpperStarCompCondensedModIso l f).app A)).hom_inv_id
  simp only [Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv] at hm
  have h' : (adicSheafEquivCondensedMod l S).functor.map ((adicUpperStarComp l s f).hom.app A) ≫
      (adicUpperStarCompCondensedModIso l s).hom.app ((f)^*ᵃ[l].obj A) =
        (adicUpperStarCompCondensedModIso l (s ≫ f)).hom.app A ≫
        (CondensedRing.upperStarComp (Profinite.padicAlgClRingObj l) s f).hom.app
          ((adicSheafEquivCondensedMod l R).functor.obj A) ≫
        (CondensedRing.upperStar (Profinite.padicAlgClRingObj l) s).map
          ((adicUpperStarCompCondensedModIso l f).inv.app A) := by
    calc _ = (adicSheafEquivCondensedMod l S).functor.map ((adicUpperStarComp l s f).hom.app A) ≫
          (adicUpperStarCompCondensedModIso l s).hom.app ((f)^*ᵃ[l].obj A) ≫
          (CondensedRing.upperStar (Profinite.padicAlgClRingObj l) s).map
            ((adicUpperStarCompCondensedModIso l f).hom.app A) ≫
          (CondensedRing.upperStarComp (Profinite.padicAlgClRingObj l) s f).inv.app
            ((adicSheafEquivCondensedMod l R).functor.obj A) ≫
          (CondensedRing.upperStarComp (Profinite.padicAlgClRingObj l) s f).hom.app
            ((adicSheafEquivCondensedMod l R).functor.obj A) ≫
          (CondensedRing.upperStar (Profinite.padicAlgClRingObj l) s).map
            ((adicUpperStarCompCondensedModIso l f).inv.app A) := by
          rw [Iso.inv_hom_id_app_assoc, hm]
          simp only [Functor.comp_obj, Category.comp_id]
      _ = _ := by
          have hE := ((adicSheafEquivCondensedMod l S).functor.mapIso
            ((adicUpperStarComp l s f).app A)).hom_inv_id
          simp only [Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv] at hE
          rw [← reassoc_of% h, reassoc_of% hE]
  rw [condensedSectionOfAdicSection, condensedSectionOfAdicSection, Functor.map_comp,
    Category.assoc, Category.assoc, h']
  simp only [Category.assoc]

/-- The comparison of the two pullbacks along an isomorphism, followed by `e^* ≅ (e⁻¹)_*` of
`ℓ`-adic sheaves, is `e^* ≅ (e⁻¹)_*` of module objects followed by the comparison of the
pushforwards. -/
theorem adicUpperStarCompCondensedModIso_inv_app_comp_map_adicUpperStarIsoLowerStarInv_hom_app
    {S T : Scheme.{u}} (e : S ≅ T) (A : AdicSheaf l T) :
    (adicUpperStarCompCondensedModIso l e.hom).inv.app A ≫
        (adicSheafEquivCondensedMod l S).functor.map
          ((adicUpperStarIsoLowerStarInv l e).hom.app A) =
      (CondensedRing.upperStarIsoLowerStarInv (Profinite.padicAlgClRingObj l) e).hom.app
          ((adicSheafEquivCondensedMod l T).functor.obj A) ≫
        (adicLowerStarCompCondensedModIso l e.inv).inv.app A := by
  have := congrArg (fun t ↦ NatTrans.app t A) (adicUpperStarCompCondensedModIso_inv_of_iso l e)
  simp only [TwoSquare.whiskerLeft, TwoSquare.whiskerRight] at this
  have h2 : (adicUpperStarCompCondensedModIso l e.hom).inv.app A =
      (CondensedRing.upperStarIsoLowerStarInv (Profinite.padicAlgClRingObj l) e).hom.app
          ((adicSheafEquivCondensedMod l T).functor.obj A) ≫
        (adicLowerStarCompCondensedModIso l e.inv).inv.app A ≫
        (adicSheafEquivCondensedMod l S).functor.map ((adicUpperStarIsoLowerStarInv l e).inv.app A)
            :=
    by simpa only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Category.assoc] using this
  have hE := ((adicSheafEquivCondensedMod l S).functor.mapIso
    ((adicUpperStarIsoLowerStarInv l e).app A)).inv_hom_id
  simp only [Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv] at hE
  rw [h2, Category.assoc, Category.assoc, hE]
  simp only [Functor.comp_obj, Category.comp_id]

/-- **The Frobenius of a geometric stalk in the two models.** Let `s : S ⟶ T`, `σ` an
endomorphism of `S` and `e` an automorphism of `T` with `σ ≫ s = s ≫ e`. For an `ℓ`-adic section
`v` of `s^* A` and a morphism `φ : (e⁻¹)_* A ⟶ B`, the condensed section of the section of
`s^* B` obtained by pulling `v` back along `σ` and applying `s^*` of `e^* A ≅ (e⁻¹)_* A ⟶ B`
is the pullback along `σ` of the condensed section of `v` followed by the same composite in the
condensed model. -/
theorem condensedSectionOfAdicSection_frobenius {S T : Scheme.{u}} (s : S ⟶ T) (σ : S ⟶ S)
    (e : T ≅ T) (h : σ ≫ s = s ≫ e.hom) (A B : AdicSheaf l T) (φ : (e.inv)_*ᵃ[l].obj A ⟶ B)
    (v : AdicSheaf.unit l S ⟶ (s)^*ᵃ[l].obj A) :
    condensedSectionOfAdicSection s B (adicUpperStarSectionMap σ s h A v ≫
        (adicUpperStarComp l s e.hom).hom.app A ≫
        (s)^*ᵃ[l].map ((adicUpperStarIsoLowerStarInv l e).hom.app A ≫ φ)) =
      CondensedRing.upperStarSectionMap (Profinite.padicAlgClRingObj l) σ h
          ((adicSheafEquivCondensedMod l T).functor.obj A) (condensedSectionOfAdicSection s A v) ≫
        (CondensedRing.upperStarComp (Profinite.padicAlgClRingObj l) s e.hom).hom.app
          ((adicSheafEquivCondensedMod l T).functor.obj A) ≫
        (CondensedRing.upperStar (Profinite.padicAlgClRingObj l) s).map
          ((CondensedRing.upperStarIsoLowerStarInv (Profinite.padicAlgClRingObj l) e).hom.app
              ((adicSheafEquivCondensedMod l T).functor.obj A) ≫
            (adicLowerStarCompCondensedModIso l e.inv).inv.app A ≫
            (adicSheafEquivCondensedMod l T).functor.map φ) := by
  rw [← Category.assoc, ← condensedSectionOfAdicSection_comp_map,
    condensedSectionOfAdicSection_comp_adicUpperStarComp_hom,
    condensedSectionOfAdicSection_adicUpperStarSectionMap]
  simp only [Category.assoc, ← Functor.map_comp]
  rw [Functor.map_comp (adicSheafEquivCondensedMod l T).functor,
    reassoc_of%
        (adicUpperStarCompCondensedModIso_inv_app_comp_map_adicUpperStarIsoLowerStarInv_hom_app
    e A)]

/-- `condensedSectionOfAdicSection_frobenius` for a module object `M` equal to the module object of
`A`. -/
theorem condensedSectionOfAdicSection_frobenius_of_eq {S T : Scheme.{u}} (s : S ⟶ T)
    (σ : S ⟶ S) (e : T ≅ T) (h : σ ≫ s = s ≫ e.hom) (A B : AdicSheaf l T)
    (φ : (e.inv)_*ᵃ[l].obj A ⟶ B) (v : AdicSheaf.unit l S ⟶ (s)^*ᵃ[l].obj A)
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj l) T))
    (hM : (adicSheafEquivCondensedMod l T).functor.obj A = M) :
    condensedSectionOfAdicSection s B (adicUpperStarSectionMap σ s h A v ≫
        (adicUpperStarComp l s e.hom).hom.app A ≫
        (s)^*ᵃ[l].map ((adicUpperStarIsoLowerStarInv l e).hom.app A ≫ φ)) =
      CondensedRing.upperStarSectionMap (Profinite.padicAlgClRingObj l) σ h M
          (condensedSectionOfAdicSection s A v ≫ eqToHom (congrArg
            (fun N ↦ (CondensedRing.upperStar (Profinite.padicAlgClRingObj l) s).obj N) hM)) ≫
        (CondensedRing.upperStarComp (Profinite.padicAlgClRingObj l) s e.hom).hom.app M ≫
        (CondensedRing.upperStar (Profinite.padicAlgClRingObj l) s).map
          ((CondensedRing.upperStarIsoLowerStarInv (Profinite.padicAlgClRingObj l) e).hom.app M ≫
            eqToHom (congrArg
              (fun N ↦ (CondensedRing.lowerStar (Profinite.padicAlgClRingObj l) e.inv).obj N)
              hM.symm) ≫
            (adicLowerStarCompCondensedModIso l e.inv).inv.app A ≫
            (adicSheafEquivCondensedMod l T).functor.map φ) := by
  subst hM
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact condensedSectionOfAdicSection_frobenius s σ e h A B φ v

end Transfer


section Adic

variable {l : ℕ} [Fact l.Prime]

/-- The global section of `v : ℚ̄_ℓ ⟶ s^* G`, as an element of the global sections of the pullback
of the underlying sheaf of `G`. -/
def stalkSection {S Y : Scheme.{u}} {G : AdicSheaf l Y} {s : S ⟶ Y}
    (v : AdicSheaf.unit l S ⟶ (s)^*ᵃ[l].obj G) :
    (Sheaf.Γ (Scheme.ProEt.topology S) (WeilCoefficients.{u} l)).obj
      ((s)^*[WeilCoefficients.{u} l].obj G.X) :=
  globalSectionOfModHom v

/-- `stalkSection`, as an element of the `ℚ̄_ℓ`-vector space of global sections. -/
def stalkElement {S Y : Scheme.{u}} {G : AdicSheaf l Y} {s : S ⟶ Y}
    (v : AdicSheaf.unit l S ⟶ (s)^*ᵃ[l].obj G) :
    (WeilCoefficients.toModuleCat l).obj ((Sheaf.Γ (Scheme.ProEt.topology S)
      (WeilCoefficients.{u} l)).obj ((s)^*[WeilCoefficients.{u} l].obj G.X)) :=
  stalkSection v

/-- `stalkElement` is bijective: the morphisms `ℚ̄_ℓ ⟶ s^* G` are the global sections of
`s^* G`. -/
theorem bijective_stalkElement {S Y : Scheme.{u}} (G : AdicSheaf l Y) (s : S ⟶ Y) :
    Function.Bijective (stalkElement (G := G) (s := s)) :=
  bijective_globalSectionOfModHom _

/-- `stalkElement` is additive. -/
theorem stalkElement_add {S Y : Scheme.{u}} {G : AdicSheaf l Y} {s : S ⟶ Y}
    (v v' : AdicSheaf.unit l S ⟶ (s)^*ᵃ[l].obj G) :
    stalkElement (v + v') = stalkElement v + stalkElement v' :=
  globalSectionOfModHom_add v v'

/-- `stalkElement` of a section followed by the multiplication by `c` is `c` times
`stalkElement` of the section. -/
theorem stalkElement_comp_smul {S Y : Scheme.{u}} {G : AdicSheaf l Y} {s : S ⟶ Y}
    (v : AdicSheaf.unit l S ⟶ (s)^*ᵃ[l].obj G) (c : PadicAlgCl l) :
    stalkElement (v ≫ AdicSheaf.smul (ULift.up c) _) = c • stalkElement v :=
  adicGlobalSectionOfHom_comp_smul v c

/-- The transport of global sections along an equality of morphisms is the global sections of the
corresponding congruence isomorphism of pullbacks. -/
theorem eqToHom_globalSections_upperStar {S Y : Scheme.{u}}
    (N : Sheaf (Scheme.ProEt.topology Y) (WeilCoefficients.{u} l)) {t t' : S ⟶ Y} (h : t = t') :
    eqToHom (congrArg (fun r ↦ (Sheaf.Γ (Scheme.ProEt.topology S) (WeilCoefficients.{u} l)).obj
        ((r)^*[WeilCoefficients.{u} l].obj N)) h) =
      (Sheaf.Γ _ _).map ((ProEtale.upperStarCongr (WeilCoefficients.{u} l) h).hom.app N) := by
  subst h
  simp only [eqToHom_refl, ProEtale.upperStarCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app]
  exact (CategoryTheory.Functor.map_id _ _).symm

/-- The pullback of global sections along `g`, followed by the composition isomorphism of
pullbacks, on the global section of an `ℓ`-adic section. -/
theorem map_upperStarComp_inv_globalSectionsToUpperStar {T S S' : Scheme.{u}} (s : S ⟶ T)
    (g : S' ⟶ S) (M : AdicSheaf l T) (v : AdicSheaf.unit l S ⟶ (s)^*ᵃ[l].obj M) :
    ((Sheaf.Γ _ _).map ((ProEtale.upperStarComp (WeilCoefficients.{u} l) g s).inv.app M.X)).hom
        (((globalSectionsToUpperStar (WeilCoefficients.{u} l) g).app
          ((s)^*[WeilCoefficients.{u} l].obj M.X)).hom (globalSectionOfModHom v)) =
      globalSectionOfModHom (((adicUpperStarUnitIso l g).inv ≫ (g)^*ᵃ[l].map v) ≫
        (adicUpperStarComp l g s).inv.app M) := by
  have hB : ((globalSectionsToUpperStar (WeilCoefficients.{u} l) g).app
        ((s)^*[WeilCoefficients.{u} l].obj M.X)).hom (globalSectionOfModHom v) =
      globalSectionOfModHom ((adicUpperStarUnitIso l g).inv ≫ (g)^*ᵃ[l].map v) :=
    globalSectionsToUpperStar_globalSectionOfModHom g v
  rw [hB, globalSectionOfModHom_comp ((adicUpperStarUnitIso l g).inv ≫ (g)^*ᵃ[l].map v),
    adicUpperStarComp_inv_app_hom]
  rfl

/-- The congruence isomorphism of pullbacks on the global section of an `ℓ`-adic section. -/
theorem map_upperStarCongr_globalSectionOfModHom {S Y : Scheme.{u}} (M : AdicSheaf l Y)
    {t t' : S ⟶ Y} (h : t = t') (w : AdicSheaf.unit l S ⟶ (t)^*ᵃ[l].obj M) :
    ((Sheaf.Γ _ _).map ((ProEtale.upperStarCongr (WeilCoefficients.{u} l) h).hom.app M.X)).hom
        (globalSectionOfModHom w) =
      globalSectionOfModHom (w ≫ (adicUpperStarCongr l h).hom.app M) := by
  subst h
  simp only [ProEtale.upperStarCongr, adicUpperStarCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Category.comp_id, CategoryTheory.Functor.map_id, ModuleCat.id_apply]

/-- The composition isomorphism `(s ≫ e)^* ≅ s^* e^*`, followed by `s^*` of `e^* ≅ (e⁻¹)_*` and
of `φ`, on the global section of an `ℓ`-adic section. -/
theorem globalSectionOfModHom_comp_upperStarComp_hom_comp {S T : Scheme.{u}} (s : S ⟶ T)
    (e : T ≅ T) (A B : AdicSheaf l T) (φ : (e.inv)_*ᵃ[l].obj A ⟶ B)
    (w : AdicSheaf.unit l S ⟶ (s ≫ e.hom)^*ᵃ[l].obj A) :
    globalSectionOfModHom (w ≫ (adicUpperStarComp l s e.hom).hom.app A ≫
        (s)^*ᵃ[l].map ((adicUpperStarIsoLowerStarInv l e).hom.app A ≫ φ)) =
      ((Sheaf.Γ _ _).map ((ProEtale.upperStarComp (WeilCoefficients.{u} l) s e.hom).hom.app A.X ≫
        (s)^*[WeilCoefficients.{u} l].map
          ((ProEtale.upperStarIsoLowerStarInv (WeilCoefficients.{u} l) e).hom.app A.X ≫
            φ.hom))).hom (globalSectionOfModHom w) := by
  rw [globalSectionOfModHom_comp, Mod.comp_hom', adicUpperStarComp_hom_app_hom,
    adicUpperStar_map_hom, Mod.comp_hom', adicUpperStarIsoLowerStarInv_hom_app_hom]
  rfl

/-- The equality `Γ((σ ≫ s)^* N) = Γ((s ≫ e)^* N)` for `s ≫ e = σ ≫ s`. -/
theorem globalSections_upperStar_eq {S Y : Scheme.{u}}
    (N : Sheaf (Scheme.ProEt.topology Y) (WeilCoefficients.{u} l)) {e : Y ≅ Y} {σ : S ≅ S}
    {s : S ⟶ Y} (hs : s ≫ e.hom = σ.hom ≫ s) :
    (Sheaf.Γ (Scheme.ProEt.topology S) (WeilCoefficients.{u} l)).obj
        ((σ.hom ≫ s)^*[WeilCoefficients.{u} l].obj N) =
      (Sheaf.Γ (Scheme.ProEt.topology S) (WeilCoefficients.{u} l)).obj
        ((s ≫ e.hom)^*[WeilCoefficients.{u} l].obj N) := by
  rw [hs]

/-- The first part of the stalk Frobenius on the global section of an `ℓ`-adic section:
`Γ(s^* G) ≅ Γ(σ^* s^* G) ≅ Γ((σ ≫ s)^* G)`. -/
theorem stalkSection_upperStarComp_inv {S Y : Scheme.{u}} (G : AdicSheaf l Y) (σ : S ≅ S)
    (s : S ⟶ Y) (v : AdicSheaf.unit l S ⟶ (s)^*ᵃ[l].obj G) :
    ((Sheaf.Γ (Scheme.ProEt.topology S) (WeilCoefficients.{u} l)).map
        ((ProEtale.upperStarComp (WeilCoefficients.{u} l) σ.hom s).app G.X).inv).hom
      (((globalSectionsUpperStarIso (WeilCoefficients.{u} l) σ).inv.app
        ((s)^*[WeilCoefficients.{u} l].obj G.X)).hom (stalkSection v)) =
      stalkSection (((adicUpperStarUnitIso l σ.hom).inv ≫ (σ.hom)^*ᵃ[l].map v) ≫
        (adicUpperStarComp l σ.hom s).inv.app G) := by
  have h2 : (globalSectionsUpperStarIso (WeilCoefficients.{u} l) σ).inv.app
        ((s)^*[WeilCoefficients.{u} l].obj G.X) =
      (globalSectionsToUpperStar (WeilCoefficients.{u} l) σ.hom).app
        ((s)^*[WeilCoefficients.{u} l].obj G.X) :=
    ((((globalSectionsUpperStarIso (WeilCoefficients.{u} l) σ).app _).comp_hom_eq_id).1
      (globalSectionsToUpperStar_app_comp_globalSectionsUpperStarIso _ σ _)).symm
  rw [h2, Iso.app_inv, stalkSection, stalkSection]
  exact map_upperStarComp_inv_globalSectionsToUpperStar s σ.hom G v

/-- The second part of the stalk Frobenius on the global section of an `ℓ`-adic section:
`Γ((σ ≫ s)^* G) = Γ((s ≫ e)^* G)`. -/
theorem stalkSection_eqToHom {S Y : Scheme.{u}} (G : AdicSheaf l Y) {e : Y ≅ Y} {σ : S ≅ S}
    {s : S ⟶ Y} (hs : s ≫ e.hom = σ.hom ≫ s)
    (w : AdicSheaf.unit l S ⟶ (σ.hom ≫ s)^*ᵃ[l].obj G) :
    (eqToHom (globalSections_upperStar_eq G.X hs)).hom (stalkSection w) =
      stalkSection (w ≫ (adicUpperStarCongr l hs.symm).hom.app G) := by
  rw [show eqToHom (globalSections_upperStar_eq G.X hs) = eqToHom (congrArg
    (fun r ↦ (Sheaf.Γ (Scheme.ProEt.topology S) (WeilCoefficients.{u} l)).obj
      ((r)^*[WeilCoefficients.{u} l].obj G.X)) hs.symm) from rfl,
    eqToHom_globalSections_upperStar G.X hs.symm, stalkSection, stalkSection]
  exact map_upperStarCongr_globalSectionOfModHom G hs.symm w

/-- The third part of the stalk Frobenius on the global section of an `ℓ`-adic section:
`Γ((s ≫ e)^* G) ≅ Γ(s^* e^* G) ≅ Γ(s^* (e⁻¹)_* G) ≅ Γ(s^* G)`. -/
theorem stalkSection_frobeniusIso {S Y : Scheme.{u}} (G : AdicSheaf l Y) (e : Y ≅ Y)
    (s : S ⟶ Y) (φ : (e.inv)_*ᵃ[l].obj G ≅ G)
    (w : AdicSheaf.unit l S ⟶ (s ≫ e.hom)^*ᵃ[l].obj G) :
    ((Sheaf.Γ (Scheme.ProEt.topology S) (WeilCoefficients.{u} l)).map
        ((ProEtale.upperStarComp (WeilCoefficients.{u} l) s e.hom).app G.X ≪≫
          (s)^*[WeilCoefficients.{u} l].mapIso
            ((ProEtale.upperStarIsoLowerStarInv (WeilCoefficients.{u} l) e).app G.X ≪≫
              (AdicSheaf.forget Y).mapIso φ)).hom).hom (stalkSection w) =
      stalkSection (w ≫ (adicUpperStarComp l s e.hom).hom.app G ≫
        (s)^*ᵃ[l].map ((adicUpperStarIsoLowerStarInv l e).hom.app G ≫ φ.hom)) := by
  rw [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Mod.forget_map, stalkSection, stalkSection]
  exact (globalSectionOfModHom_comp_upperStarComp_hom_comp s e G G φ.hom w).symm

/-- An isomorphism of the shape of the stalk Frobenius, for arbitrary functors: for
`f₁ : a ≅ F (G₁ N)`, `gS : F ⋙ Γ' ≅ Γ'`, an equality `Γ' a = Γ' c` and `f₃ : c ≅ G₁ N`, the
composite `Γ' (G₁ N) ≅ Γ' (F (G₁ N)) ≅ Γ' a = Γ' c ≅ Γ' (G₁ N)`. (Stating the computation of this
composite for functor variables keeps the kernel from unfolding the global sections functor.) -/
def frobeniusShapeIso {CY CS : Type*} [Category CY] [Category CS] (G₁ : CY ⥤ CS)
    (F : CS ⥤ CS) (Γ' : CS ⥤ WeilCoefficients.{u} l) (N : CY) {a c : CS}
    (f₁ : a ≅ (G₁ ⋙ F).obj N) (gS : F ⋙ Γ' ≅ Γ') (p : Γ'.obj a = Γ'.obj c)
    (f₃ : c ≅ G₁.obj N) : Γ'.obj (G₁.obj N) ≅ Γ'.obj (G₁.obj N) :=
  (Γ'.mapIso f₁ ≪≫ gS.app (G₁.obj N)).symm ≪≫ eqToIso p ≪≫ Γ'.mapIso f₃

/-- The value of `frobeniusShapeIso` on an element, computed in three steps. -/
theorem frobeniusShapeIso_hom_apply {CY CS : Type*} [Category CY] [Category CS] (G₁ : CY ⥤ CS)
    (F : CS ⥤ CS) (Γ' : CS ⥤ WeilCoefficients.{u} l) (N : CY) {a c : CS}
    (f₁ : a ≅ (G₁ ⋙ F).obj N) (gS : F ⋙ Γ' ≅ Γ') (p : Γ'.obj a = Γ'.obj c)
    (f₃ : c ≅ G₁.obj N) (x : Γ'.obj (G₁.obj N)) (y : Γ'.obj a) (z : Γ'.obj c)
    (w : Γ'.obj (G₁.obj N))
    (h12 : (Γ'.map f₁.inv).hom ((gS.inv.app (G₁.obj N)).hom x) = y)
    (h3 : (eqToHom p).hom y = z) (h4 : (Γ'.map f₃.hom).hom z = w) :
    (frobeniusShapeIso G₁ F Γ' N f₁ gS p f₃).hom.hom x = w := by
  rw [frobeniusShapeIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, eqToIso.hom,
    Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_inv, ModuleCat.hom_comp, ModuleCat.hom_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  exact (congrArg (fun t ↦ (Γ'.map f₃.hom).hom ((eqToHom p).hom t)) h12).trans
    ((congrArg (fun t ↦ (Γ'.map f₃.hom).hom t) h3).trans h4)

/-- **The stalk Frobenius on global sections of `ℓ`-adic sections.** For `s : S ⟶ Y`,
automorphisms `σ` of `S` and `e` of `Y` with `s ≫ e = σ ≫ s` and `φ : (e⁻¹)_* G ≅ G`, the
stalk-Frobenius composite `Γ(s^* G) ≅ Γ((σ ≫ s)^* G) = Γ((s ≫ e)^* G) ≅ Γ(s^* G)` sends the
global section of `v : ℚ̄_ℓ ⟶ s^* G` to the global section of the pullback of `v` along `σ`
followed by `s^*` of `e^* G ≅ (e⁻¹)_* G ≅ G`. -/
theorem frobeniusShapeIso_hom_stalkSection {S Y : Scheme.{u}} (G : AdicSheaf l Y)
    (e : Y ≅ Y) (σ : S ≅ S) (s : S ⟶ Y) (hs : s ≫ e.hom = σ.hom ≫ s)
    (φ : (e.inv)_*ᵃ[l].obj G ≅ G) (v : AdicSheaf.unit l S ⟶ (s)^*ᵃ[l].obj G) :
    (frobeniusShapeIso (s)^*[WeilCoefficients.{u} l] (σ.hom)^*[WeilCoefficients.{u} l]
        (Sheaf.Γ (Scheme.ProEt.topology S) (WeilCoefficients.{u} l)) G.X
        ((ProEtale.upperStarComp (WeilCoefficients.{u} l) σ.hom s).app G.X)
        (globalSectionsUpperStarIso (WeilCoefficients.{u} l) σ) (globalSections_upperStar_eq G.X hs)
        ((ProEtale.upperStarComp (WeilCoefficients.{u} l) s e.hom).app G.X ≪≫
          (s)^*[WeilCoefficients.{u} l].mapIso
            ((ProEtale.upperStarIsoLowerStarInv (WeilCoefficients.{u} l) e).app G.X ≪≫
              (AdicSheaf.forget Y).mapIso φ))).hom.hom (stalkSection v) =
      stalkSection (((((adicUpperStarUnitIso l σ.hom).inv ≫ (σ.hom)^*ᵃ[l].map v) ≫
        (adicUpperStarComp l σ.hom s).inv.app G) ≫ (adicUpperStarCongr l hs.symm).hom.app G) ≫
        (adicUpperStarComp l s e.hom).hom.app G ≫
        (s)^*ᵃ[l].map ((adicUpperStarIsoLowerStarInv l e).hom.app G ≫ φ.hom)) :=
  frobeniusShapeIso_hom_apply _ _ _ _ _ _ _ _ _ _ _ _ (stalkSection_upperStarComp_inv G σ s v)
    (stalkSection_eqToHom G hs _) (stalkSection_frobeniusIso G e s φ _)

variable {k₀ : Type u} [Field k₀] [Finite k₀] [Fact (ringChar k₀ ≠ l)]
  {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k₀))]

/-- The Frobenius of the stalk `F.stalkAt s m` is `frobeniusShapeIso` of the pullback along `s`,
the pullback along `σᵐ` and the global sections. -/
theorem stalkAt_frobenius_eq_linearEquivOfIso (F : WeilSheaf k₀ l X)
    (s : Spec (.of (AlgebraicClosure k₀)) ⟶ (X ↘ Spec (CommRingCat.of k₀)).geometricFiber)
    (m : ℕ) (hs : s ≫ ((X ↘ Spec (CommRingCat.of k₀)).geometricGaloisFrobenius ^ m).asIso.hom =
      (specGeometricFrobenius k₀ ^ m).asIso.hom ≫ s) :
    (F.stalkAt s m hs).frobenius = WeilCoefficients.linearEquivOfIso
      (frobeniusShapeIso (s)^*[WeilCoefficients.{u} l]
        ((specGeometricFrobenius k₀ ^ m).asIso.hom)^*[WeilCoefficients.{u} l]
        (Sheaf.Γ (Scheme.ProEt.topology _) (WeilCoefficients.{u} l)) F.obj.carrier.X
        ((ProEtale.upperStarComp (WeilCoefficients.{u} l)
          (specGeometricFrobenius k₀ ^ m).asIso.hom s).app F.obj.carrier.X)
        (globalSectionsUpperStarIso (WeilCoefficients.{u} l) (specGeometricFrobenius k₀ ^ m).asIso)
        (globalSections_upperStar_eq F.obj.carrier.X hs)
        ((ProEtale.upperStarComp (WeilCoefficients.{u} l) s
          ((X ↘ Spec (CommRingCat.of k₀)).geometricGaloisFrobenius ^ m).asIso.hom).app
            F.obj.carrier.X ≪≫
          (s)^*[WeilCoefficients.{u} l].mapIso
            ((ProEtale.upperStarIsoLowerStarInv (WeilCoefficients.{u} l)
              ((X ↘ Spec (CommRingCat.of k₀)).geometricGaloisFrobenius ^ m).asIso).app
                F.obj.carrier.X ≪≫
              (ProEtale.AdicSheaf.forget _).mapIso (F.frobeniusPowIso m)))) :=
  rfl

/-- **The Frobenius of a geometric stalk on global sections.** The Frobenius of `F.stalkAt s m`
sends the global section of `v : ℚ̄_ℓ ⟶ s^* F` to the global section of the pullback of `v` along
`σᵐ` followed by `s^*` of `(Frᵐ)^* F ≅ (Fr⁻ᵐ)_* F ≅ F`. -/
theorem stalkAt_frobenius_stalkSection (F : WeilSheaf k₀ l X)
    (s : Spec (.of (AlgebraicClosure k₀)) ⟶ (X ↘ Spec (CommRingCat.of k₀)).geometricFiber)
    (m : ℕ) (hs : s ≫ ((X ↘ Spec (CommRingCat.of k₀)).geometricGaloisFrobenius ^ m).asIso.hom =
      (specGeometricFrobenius k₀ ^ m).asIso.hom ≫ s)
    (v : AdicSheaf.unit l (Spec (.of (AlgebraicClosure k₀))) ⟶ (s)^*ᵃ[l].obj F.obj.carrier) :
    (F.stalkAt s m hs).frobenius (stalkSection v) =
      stalkSection (adicUpperStarSectionMap (specGeometricFrobenius k₀ ^ m).asIso.hom s hs.symm
          F.obj.carrier v ≫
        (adicUpperStarComp l s
          ((X ↘ Spec (CommRingCat.of k₀)).geometricGaloisFrobenius ^ m).asIso.hom).hom.app
            F.obj.carrier ≫
        (s)^*ᵃ[l].map ((adicUpperStarIsoLowerStarInv l
          ((X ↘ Spec (CommRingCat.of k₀)).geometricGaloisFrobenius ^ m).asIso).hom.app
            F.obj.carrier ≫ (F.frobeniusPowIso m).hom)) := by
  rw [stalkAt_frobenius_eq_linearEquivOfIso]
  refine (WeilCoefficients.linearEquivOfIso_apply_eq_toModuleCat_map _ _).trans
    ((ModuleCat.restrictScalars.map_apply _ _ _).trans
      ((frobeniusShapeIso_hom_stalkSection F.obj.carrier _ _ s hs (F.frobeniusPowIso m) v).trans
        ?_))
  rw [adicUpperStarSectionMap]
  simp only [Category.assoc]

end Adic

end Langlands.Geometry.LambdaAdicWeilSheaf
