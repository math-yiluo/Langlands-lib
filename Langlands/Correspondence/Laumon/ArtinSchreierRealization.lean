import Langlands.Correspondence.Laumon.ArtinSchreierDeck
import WeilConjectures.WeilSheaf.Fourier
import WeilConjectures.WeilSheaf.CondensedModelWeilDerived
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelScalar
import WeilConjectures.WeilSheaf.SmoothPurityDescentUnit
import WeilConjectures.WeilSheaf.SmoothPurityDescentNormalization
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreier
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierScalars
import WeilConjectures.WeilSheaf.CondensedModelBoundedConstructible
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelSections
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierChartAction

/-!
# The arithmetic Artin–Schreier character sheaf in the Weil realization

Let `k` be a finite field with `q` elements, `ℓ` a prime different from the characteristic of `k`,
`AS : 𝔸¹_k ⟶ 𝔸¹_k`, `x ↦ x ^ q - x`, the Artin–Schreier covering, and `ψ : k → ℚ̄_ℓ^×` an additive
character. Two constructions of the character sheaf `ℒ_ψ` on `𝔸¹_k` are compared:

* the arithmetic one, `AlgebraicGeometry.ProEtale.condensedArtinSchreierSheaf`, the image of the
  projector `P_ψ` on the pushforward `AS_* Λ` of the regular module of condensed `ℚ̲̄_ℓ`-modules,
  the sum over `a ∈ k` of the action `τ_a` of the deck translation `u ↦ u + a` of the covering
  followed by multiplication by `q⁻¹ ψ(-a)`;
* the Weil one, the image of the idempotent `e_ψ = q⁻¹ ∑_c ψ(-c) σ_c`
  (`AlgebraicGeometry.WeilSheaf.artinSchreierIdempotent`) on the Weil sheaf `AS_* ℚ̄_ℓ`.

The arithmetic sheaf is sent to a condensed Weil object on the geometric fibre `𝔸¹_{k̄}` by
`AlgebraicGeometry.ProEtale.CondensedRing.geometricFiberWeilLowerStar` (pullback `p^*` along
`p : 𝔸¹_{k̄} ⟶ 𝔸¹_k` with its Frobenius structure); the Weil sheaf is sent there by
`AlgebraicGeometry.ProEtaleWeilSheaf.toCondensed` (the model equivalence `E` of `ℓ`-adic sheaves
with condensed modules). The main result,
`AlgebraicGeometry.ProEtale.condensedArtinSchreierSheaf_weil_comparison`, says that the two results
are isomorphic condensed Weil objects; `condensedArtinSchreierSheafWeilIso` is an isomorphism
chosen from it.

The proof compares the pushforwards first. The isomorphism `α : p^* AS_* Λ ≅ E (AS_* ℚ̄_ℓ)` is the
composite of the base change isomorphism of `p^*` and `AS_*`, the descent description of the
constant sheaf, and the comparison of pushforwards with the model equivalence. Its underlying
morphism is computed (`artinSchreierPushforwardWeilIso_hom_hom_f`); it intertwines `p^* τ_a` with
`E σ_a` (`artinSchreier_translation_underlying`, from the base change of deck endomorphisms in
`Langlands.Correspondence.Laumon.ArtinSchreierDeck`), and multiplication by `b ∈ ℚ̄_ℓ` with the
action of the constant section `b` (`adicSheafEquivCondensedMod_map_smul_lowerStar_unit`). Writing
both projectors as weighted sums of translations
(`upperStar_map_condensedArtinSchreierProjector`, `toCondensed_map_artinSchreierIdempotent_hom_f`),
`α` intertwines them (`artinSchreierPushforwardWeilIso_projector`), and exactness of the two
functors identifies the images.

The isomorphisms `α` and its parts are written as local notations rather than definitions: their
statements must keep the instance terms of the modules where the functors are defined, which
auxiliary definitions would abstract.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj

-- The pullback of module objects carries two monoidal structures in the import closure; the
-- results of weil-conjectures used here are stated with `CondensedRing.monoidal_upperStar`.
attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.internalPullMonoidal
-- The monoidal structure on abelian sheaves for which the six operations are stated.
attribute [-instance] CategoryTheory.sfbRegularAbMonoidal

namespace AlgebraicGeometry.ProEtale

variable (k : Type u) [Field k] [Finite k] (l : ℕ) [Fact l.Prime]

set_option quotPrecheck false in
local notation "S̄" => (affineLine k ↘ Spec (CommRingCat.of k)).geometricFiber
set_option quotPrecheck false in
local notation "ĀS" => affineLine.geometricArtinSchreierMap k

set_option quotPrecheck false in
/-- The comparison `E (ĀS_* ℚ̄_ℓ) ≅ ĀS_* ℚ̲̄_ℓ` of the pushforward of the constant `ℓ`-adic sheaf along
the geometric Artin–Schreier map with the pushforward of the regular condensed module. -/
local notation "βAS" =>
  ((adicLowerStarCompCondensedModIso l (ĀS)).app (AdicSheaf.unit l S̄) ≪≫
    (CondensedRing.lowerStar (Profinite.padicAlgClRingObj l) (ĀS)).mapIso
      (adicSheafEquivCondensedModUnitIso l S̄))

/-- The underlying morphism of the comparison `βAS`. -/
theorem artinSchreierPushforwardCondensedIso_hom_hom :
    (βAS).hom.hom =
      (ĀS)_*[Ab.{u + 1}].map (condensedRingObjIsoForgetAb l S̄).inv := by
  rw [Iso.trans_hom, Mod.comp_hom', Iso.app_hom,
    adicLowerStarCompCondensedModIso_hom_app_hom, Functor.mapIso_hom,
    CondensedRing.lowerStar_map_hom, adicSheafEquivCondensedModUnitIso_hom_hom]
  exact Category.id_comp _

/-- `forgetAb` applied to a pushforward-composite-transport morphism of sheaves of `ℚ̄_ℓ`-modules. -/
theorem weilCoefficientsForgetAb_map_lowerStar_comp {T R : Scheme.{u}} (σ : T ⟶ T) (f : T ⟶ R)
    (h : σ ≫ f = f) {F G : Sheaf (Scheme.ProEt.topology T) (WeilCoefficients.{u} l)}
    (x : F ⟶ (σ)_*[WeilCoefficients.{u} l].obj G) :
    (weilCoefficientsForgetAb l R).map ((f)_*[WeilCoefficients.{u} l].map x ≫
        (lowerStarComp (WeilCoefficients.{u} l) σ f).hom.app G ≫
        (lowerStarCongr (WeilCoefficients.{u} l) h).hom.app G) =
      (f)_*[Ab.{u + 1}].map ((weilCoefficientsForgetAb l T).map x) ≫
        (lowerStarComp Ab.{u + 1} σ f).hom.app ((weilCoefficientsForgetAb l T).obj G) ≫
        (lowerStarCongr Ab.{u + 1} h).hom.app ((weilCoefficientsForgetAb l T).obj G) := by
  rw [Functor.map_comp, Functor.map_comp, weilCoefficientsForgetAb_map_lowerStarComp_hom_app,
    weilCoefficientsForgetAb_map_lowerStarCongr_hom_app]
  rfl

/-- The underlying morphism of abelian sheaves of the translation action on `ĀS_* ℚ̄_ℓ`. -/
theorem weilCoefficientsForgetAb_map_artinSchreierTranslationSheafHom_hom (c : k) :
    (weilCoefficientsForgetAb l S̄).map (artinSchreierTranslationSheafHom l c).hom =
      (ĀS)_*[Ab.{u + 1}].map ((weilCoefficientsForgetAb l S̄).map
          (adicConstantSheafLowerStarIso l (affineLine.geometricTranslationIso k c)).inv) ≫
        (lowerStarComp Ab.{u + 1} (affineLine.geometricTranslationIso k c).hom (ĀS)).hom.app
          ((weilCoefficientsForgetAb l S̄).obj (adicConstantSheaf l S̄)) ≫
        (lowerStarCongr Ab.{u + 1}
          (affineLine.geometricTranslation_comp_artinSchreierMap k c)).hom.app
          ((weilCoefficientsForgetAb l S̄).obj (adicConstantSheaf l S̄)) := by
  rw [artinSchreierTranslationSheafHom_hom]
  exact weilCoefficientsForgetAb_map_lowerStar_comp l _ _ _ _

/-- The underlying morphism of abelian sheaves of a regular deck endomorphism. -/
theorem regularDeckEnd_asHom_hom {X Y : Scheme.{u}} (f : X ⟶ Y) (g : X ⟶ X) (hg : g ≫ f = f) :
    (CondensedRing.regularDeckEnd (Profinite.padicAlgClRingObj l) f g hg).asHom.hom =
      (f)_*[Ab.{u + 1}].map (condensedPushforwardHom (Profinite.padicAlgClRingObj l) g) ≫
        (lowerStarComp Ab.{u + 1} g f).hom.app (condensedRingObj (Profinite.padicAlgClRingObj l) X) ≫
        (lowerStarCongr Ab.{u + 1} hg).hom.app (condensedRingObj (Profinite.padicAlgClRingObj l) X) := by
  unfold CondensedRing.regularDeckEnd
  dsimp only
  rw [Mod.comp_hom', Mod.comp_hom', CondensedRing.lowerStar_map_hom,
    CondensedRing.lowerStarComp_hom_app_hom, CondensedRing.lowerStarCongr_hom_app_hom]
  erw [CondensedRing.homEquiv_εIso_inv_hom]
  rfl

/-- Transport of an equation `p ≫ i' = i ≫ t` along isomorphisms `i` and `i'`. -/
theorem _root_.CategoryTheory.Iso.comp_inv_eq_inv_comp_of_comp_hom {C : Type*} [Category C]
    {R F R' F' : C} (i : R ≅ F) (i' : R' ≅ F') (p : R ⟶ R') (t : F ⟶ F')
    (h : p ≫ i'.hom = i.hom ≫ t) : t ≫ i'.inv = i.inv ≫ p := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

/-- Under the coefficient comparison `ℚ̲̄_ℓ,T ≅ forgetAb ℚ̄_ℓ,T`, the canonical map
`ℚ̄_ℓ ⟶ g_* ℚ̄_ℓ` of constant `ℓ`-adic sheaves is the coefficient morphism
`condensedPushforwardHom g`. -/
theorem forgetAb_map_adicConstantSheafToLowerStar_comp {T T' : Scheme.{u}} (g : T' ⟶ T) :
    ((weilCoefficientsForgetAb l T).map (adicConstantSheafToLowerStar l g) :
        (weilCoefficientsForgetAb l T).obj (adicConstantSheaf l T) ⟶
          (g)_*[Ab.{u + 1}].obj ((weilCoefficientsForgetAb l T').obj (adicConstantSheaf l T'))) ≫
        (g)_*[Ab.{u + 1}].map (condensedRingObjIsoForgetAb l T').inv =
      (condensedRingObjIsoForgetAb l T).inv ≫
        condensedPushforwardHom (Profinite.padicAlgClRingObj l) g :=
  Iso.comp_inv_eq_inv_comp_of_comp_hom (condensedRingObjIsoForgetAb l T)
    ((g)_*[Ab.{u + 1}].mapIso (condensedRingObjIsoForgetAb l T')) _ _
    (condensedPushforwardHom_comp_map_condensedRingObjIsoForgetAb_hom (l := l) g)

/-- The abstract form of the comparison of the two translation actions on underlying sheaves:
`f_* t ≫ c ≫ c' ≫ f_* ι⁻¹ = f_* ι⁻¹ ≫ f_* η ≫ c ≫ c'` for `t ≫ e_* ι⁻¹ = ι⁻¹ ≫ η`. -/
theorem lowerStar_translation_comparison {T : Scheme.{u}} (e : T ⟶ T) (f : T ⟶ T)
    (h : e ≫ f = f)
    (t : (weilCoefficientsForgetAb l T).obj (adicConstantSheaf l T) ⟶
      (e)_*[Ab.{u + 1}].obj ((weilCoefficientsForgetAb l T).obj (adicConstantSheaf l T)))
    (ht : t ≫ (e)_*[Ab.{u + 1}].map (condensedRingObjIsoForgetAb l T).inv =
      (condensedRingObjIsoForgetAb l T).inv ≫
        condensedPushforwardHom (Profinite.padicAlgClRingObj l) e) :
    ((f)_*[Ab.{u + 1}].map t ≫
        (lowerStarComp Ab.{u + 1} e f).hom.app
          ((weilCoefficientsForgetAb l T).obj (adicConstantSheaf l T)) ≫
        (lowerStarCongr Ab.{u + 1} h).hom.app
          ((weilCoefficientsForgetAb l T).obj (adicConstantSheaf l T))) ≫
      (f)_*[Ab.{u + 1}].map (condensedRingObjIsoForgetAb l T).inv =
    (f)_*[Ab.{u + 1}].map (condensedRingObjIsoForgetAb l T).inv ≫
      (f)_*[Ab.{u + 1}].map (condensedPushforwardHom (Profinite.padicAlgClRingObj l) e) ≫
        (lowerStarComp Ab.{u + 1} e f).hom.app
          (condensedRingObj (Profinite.padicAlgClRingObj l) T) ≫
        (lowerStarCongr Ab.{u + 1} h).hom.app (condensedRingObj (Profinite.padicAlgClRingObj l) T) := by
  have hc := (lowerStarCongr Ab.{u + 1} h).hom.naturality (condensedRingObjIsoForgetAb l T).inv
  have hm := (lowerStarComp Ab.{u + 1} e f).hom.naturality (condensedRingObjIsoForgetAb l T).inv
  simp only [Functor.comp_map] at hm
  rw [Category.assoc, Category.assoc, ← hc, ← reassoc_of% hm, ← Functor.map_comp_assoc, ht,
    Functor.map_comp_assoc]

/-- **The two models of the translation action.** Under `E (ĀS_* ℚ̄_ℓ) ≅ ĀS_* ℚ̲̄_ℓ`, the action of the
translation `σ_c` on the pushforward of the constant `ℓ`-adic sheaf is the regular deck endomorphism
of the pushforward of the regular condensed module defined by `σ̄_c`. -/
theorem map_artinSchreierTranslationSheafHom_comp_artinSchreierPushforwardCondensedIso_hom
    (c : k) :
    (adicSheafEquivCondensedMod l S̄).functor.map (artinSchreierTranslationSheafHom l c) ≫
        (βAS).hom =
      (βAS).hom ≫
        (CondensedRing.regularDeckEnd (Profinite.padicAlgClRingObj l) (ĀS)
          (affineLine.geometricTranslationIso k c).hom
          (affineLine.geometricTranslation_comp_artinSchreierMap k c)).asHom := by
  apply Mod.hom_ext
  rw [Mod.comp_hom', Mod.comp_hom', artinSchreierPushforwardCondensedIso_hom_hom,
    adicSheafEquivCondensedMod_functor_map_hom,
    weilCoefficientsForgetAb_map_artinSchreierTranslationSheafHom_hom, regularDeckEnd_asHom_hom]
  exact lowerStar_translation_comparison l _ _ _ _
    (forgetAb_map_adicConstantSheafToLowerStar_comp l (affineLine.geometricTranslationIso k c).hom)

end AlgebraicGeometry.ProEtale

/-- Solving `n⁻¹ ≫ a₁ ≫ a₂ = e ≫ m⁻¹` for `a₁ ≫ a₂ ≫ m`. -/
theorem CategoryTheory.Iso.comp_comp_hom_eq_of_inv_comp {C : Type*} [Category C]
    {P Q R R' S : C} (n : P ≅ Q) (m : R ≅ S) (a₁ : P ⟶ R') (a₂ : R' ⟶ R) (e : Q ⟶ S)
    (h : n.inv ≫ a₁ ≫ a₂ = e ≫ m.inv) : a₁ ≫ a₂ ≫ m.hom = n.hom ≫ e := by
  rw [← cancel_epi n.inv, ← Category.assoc, ← Category.assoc, Category.assoc n.inv, h,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

namespace AlgebraicGeometry.ProEtaleWeilSheaf

open ProEtale

variable (k₀ : Type u) [Field k₀] [Finite k₀] (l : ℕ) [Fact l.Prime]
  (X : Scheme.{u}) [X.Over (Spec (CommRingCat.of k₀))]

theorem toCondensedAdicConstantDescentIso_hom_hom_f_eq :
    (toCondensedAdicConstantDescentIso k₀ l X).hom.hom.f =
      (adicSheafEquivCondensedMod l (X ↘ Spec (CommRingCat.of k₀)).geometricFiber).functor.map
          (adicUpperStarUnitIso l (X ↘ Spec (CommRingCat.of k₀)).geometricFiberProj).inv ≫
        (adicUpperStarCompCondensedModIso l
          (X ↘ Spec (CommRingCat.of k₀)).geometricFiberProj).hom.app (AdicSheaf.unit l X) ≫
        (CondensedRing.upperStar (Profinite.padicAlgClRingObj l)
          (X ↘ Spec (CommRingCat.of k₀)).geometricFiberProj).map
          (adicSheafEquivCondensedModTensorUnitIso l X).hom :=
  rfl

theorem toCondensedAdicConstantDescentIso_hom_hom_f :
    (toCondensedAdicConstantDescentIso k₀ l X).hom.hom.f =
      (adicSheafEquivCondensedModTensorUnitIso l (X ↘ Spec (CommRingCat.of k₀)).geometricFiber).hom ≫
        (Functor.Monoidal.εIso (CondensedRing.upperStar (Profinite.padicAlgClRingObj l)
          (X ↘ Spec (CommRingCat.of k₀)).geometricFiberProj)).hom := by
  rw [toCondensedAdicConstantDescentIso_hom_hom_f_eq]
  exact Iso.comp_comp_hom_eq_of_inv_comp _
    ((CondensedRing.upperStar (Profinite.padicAlgClRingObj l)
      (X ↘ Spec (CommRingCat.of k₀)).geometricFiberProj).mapIso
        (adicSheafEquivCondensedModTensorUnitIso l X)) _ _ _
    (adicSheafEquivCondensedModTensorUnitIso_inv_comp_map_adicUpperStarUnitIso_inv
      (X ↘ Spec (CommRingCat.of k₀)).geometricFiberProj)

/-- The underlying isomorphism of the descent description of the constant sheaf. -/
theorem toCondensedAdicConstantDescentIso_forget_mapIso :
    (Endofunctor.IsoAlgebra.forget _).mapIso (toCondensedAdicConstantDescentIso k₀ l X) =
      adicSheafEquivCondensedModTensorUnitIso l (X ↘ Spec (CommRingCat.of k₀)).geometricFiber ≪≫
        Functor.Monoidal.εIso (CondensedRing.upperStar (Profinite.padicAlgClRingObj l)
          (X ↘ Spec (CommRingCat.of k₀)).geometricFiberProj) :=
  Iso.ext (toCondensedAdicConstantDescentIso_hom_hom_f k₀ l X)

/-- The underlying morphism of the inverse of the descent description of the constant sheaf. -/
theorem toCondensedAdicConstantDescentIso_inv_hom_f :
    (toCondensedAdicConstantDescentIso k₀ l X).inv.hom.f =
      (Functor.Monoidal.εIso (CondensedRing.upperStar (Profinite.padicAlgClRingObj l)
          (X ↘ Spec (CommRingCat.of k₀)).geometricFiberProj)).inv ≫
        (adicSheafEquivCondensedModTensorUnitIso l
          (X ↘ Spec (CommRingCat.of k₀)).geometricFiber).inv := by
  have h : (Endofunctor.IsoAlgebra.forget _).mapIso (toCondensedAdicConstantDescentIso k₀ l X) =
      adicSheafEquivCondensedModTensorUnitIso l (X ↘ Spec (CommRingCat.of k₀)).geometricFiber ≪≫
        Functor.Monoidal.εIso (CondensedRing.upperStar (Profinite.padicAlgClRingObj l)
          (X ↘ Spec (CommRingCat.of k₀)).geometricFiberProj) :=
    Iso.ext (toCondensedAdicConstantDescentIso_hom_hom_f k₀ l X)
  exact congrArg Iso.inv h

end AlgebraicGeometry.ProEtaleWeilSheaf

namespace AlgebraicGeometry.ProEtale.CondensedRing

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] [Finite k] {X₀ Y₀ : Scheme.{u}} {f : X₀ ⟶ Spec (.of k)}
  {g : Y₀ ⟶ Spec (.of k)} (φ : X₀ ⟶ Y₀) (h : φ ≫ g = f)

omit [IsCommMonObj Λ] in
/-- The underlying morphism of the pushforward of condensed Weil objects. -/
theorem geometricFiberMapWeilLowerStar_map_hom_f
    {K K' : Endofunctor.IsoAlgebra (lowerStar Λ f.geometricGaloisFrobenius.asIso.inv)}
    (ψ : K ⟶ K') :
    ((geometricFiberMapWeilLowerStar Λ φ h).map ψ).hom.f =
      (lowerStar Λ (Scheme.Hom.geometricFiberMap φ h)).map ψ.hom.f :=
  rfl

omit [IsCommMonObj Λ] in
/-- The underlying morphism of the pushforward of an isomorphism of condensed Weil objects. -/
theorem geometricFiberMapWeilLowerStar_mapIso_hom_hom_f
    {K K' : Endofunctor.IsoAlgebra (lowerStar Λ f.geometricGaloisFrobenius.asIso.inv)}
    (e : K ≅ K') :
    ((geometricFiberMapWeilLowerStar Λ φ h).mapIso e).hom.hom.f =
      (lowerStar Λ (Scheme.Hom.geometricFiberMap φ h)).map e.hom.hom.f :=
  rfl

/-- The underlying morphism of the geometric fibre of a morphism of module objects. -/
theorem geometricFiberWeilLowerStar_map_hom_f
    {M M' : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X₀) Ab.{u + 1}) (condensedRingObj Λ X₀)}
    (ψ : M ⟶ M') :
    ((geometricFiberWeilLowerStar Λ f).map ψ).hom.f = (upperStar Λ f.geometricFiberProj).map ψ :=
  rfl

omit [IsCommMonObj Λ] in
/-- The underlying iso of the pushforward of an isomorphism of condensed Weil objects. -/
theorem forget_mapIso_geometricFiberMapWeilLowerStar_mapIso_hom
    {K K' : Endofunctor.IsoAlgebra (lowerStar Λ f.geometricGaloisFrobenius.asIso.inv)}
    (e : K ≅ K') :
    ((Endofunctor.IsoAlgebra.forget _).mapIso ((geometricFiberMapWeilLowerStar Λ φ h).mapIso e)).hom =
      (lowerStar Λ (Scheme.Hom.geometricFiberMap φ h)).map
        ((Endofunctor.IsoAlgebra.forget _).mapIso e).hom :=
  rfl

/-- The underlying morphism of a transport along an equality of module objects followed by an
inverse isomorphism of condensed Weil objects. -/
theorem forget_mapIso_geometricFiberWeilLowerStar_eqToIso_trans_symm_hom
    {M M' : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X₀) Ab.{u + 1}) (condensedRingObj Λ X₀)}
    (hM : M = M') {K : Endofunctor.IsoAlgebra (lowerStar Λ f.geometricGaloisFrobenius.asIso.inv)}
    (e : K ≅ (geometricFiberWeilLowerStar Λ f).obj M') :
    ((Endofunctor.IsoAlgebra.forget _).mapIso
        ((geometricFiberWeilLowerStar Λ f).mapIso (eqToIso hM) ≪≫ e.symm)).hom =
      (upperStar Λ f.geometricFiberProj).map (eqToHom hM) ≫ e.inv.hom.f := by
  subst hM
  rfl

/-- The underlying morphism of a transport along an equality of module objects followed by an
inverse isomorphism of condensed Weil objects. -/
theorem geometricFiberWeilLowerStar_eqToIso_trans_symm_hom_hom_f
    {M M' : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X₀) Ab.{u + 1}) (condensedRingObj Λ X₀)}
    (hM : M = M') {K : Endofunctor.IsoAlgebra (lowerStar Λ f.geometricGaloisFrobenius.asIso.inv)}
    (e : K ≅ (geometricFiberWeilLowerStar Λ f).obj M') :
    ((geometricFiberWeilLowerStar Λ f).mapIso (eqToIso hM) ≪≫ e.symm).hom.hom.f =
      (upperStar Λ f.geometricFiberProj).map (eqToHom hM) ≫ e.inv.hom.f := by
  subst hM
  rfl

/-- The underlying iso of the geometric fibre of an isomorphism of module objects. -/
theorem forget_mapIso_geometricFiberWeilLowerStar_mapIso_hom
    {M M' : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X₀) Ab.{u + 1}) (condensedRingObj Λ X₀)}
    (e : M ≅ M') :
    ((Endofunctor.IsoAlgebra.forget _).mapIso ((geometricFiberWeilLowerStar Λ f).mapIso e)).hom =
      (upperStar Λ f.geometricFiberProj).map e.hom :=
  rfl

end AlgebraicGeometry.ProEtale.CondensedRing

namespace CategoryTheory

/-- The underlying morphism of a component of the isomorphism defined by an invertible natural
transformation of functors to algebras with invertible structure morphism. -/
theorem Endofunctor.IsoAlgebra.forget_mapIso_asIso_app_hom {C D : Type*} [Category C] [Category D]
    {F : D ⥤ D} {G H : C ⥤ Endofunctor.IsoAlgebra F} (η : G ⟶ H) [IsIso η] (X : C) :
    ((Endofunctor.IsoAlgebra.forget F).mapIso ((asIso η).app X)).hom = (η.app X).hom.f :=
  rfl

/-- The inverse of the underlying iso of a component of a natural isomorphism of functors to
algebras with invertible structure morphism. -/
theorem Endofunctor.IsoAlgebra.forget_mapIso_app_inv {C D : Type*} [Category C] [Category D]
    {F : D ⥤ D} {G H : C ⥤ Endofunctor.IsoAlgebra F} (η : G ≅ H) (X : C) :
    ((Endofunctor.IsoAlgebra.forget F).mapIso (η.app X)).inv = (η.inv.app X).hom.f :=
  rfl

/-- The underlying morphism of the inverse of a component of a natural isomorphism of functors to
algebras with invertible structure morphism. -/
theorem Endofunctor.IsoAlgebra.forget_mapIso_app_symm_hom {C D : Type*} [Category C] [Category D]
    {F : D ⥤ D} {G H : C ⥤ Endofunctor.IsoAlgebra F} (η : G ≅ H) (X : C) :
    ((Endofunctor.IsoAlgebra.forget F).mapIso (η.app X).symm).hom = (η.inv.app X).hom.f :=
  rfl


/-- The underlying morphism of a transport along an equality of algebras. -/
theorem Endofunctor.IsoAlgebra.forget_mapIso_eqToIso_hom {C : Type*} [Category C] {F : C ⥤ C}
    {A B : Endofunctor.IsoAlgebra F} (h : A = B) :
    ((Endofunctor.IsoAlgebra.forget F).mapIso (eqToIso h)).hom =
      eqToHom (congrArg Endofunctor.IsoAlgebra.carrier h) := by
  subst h
  rfl

/-- Reassociating a composite of five morphisms while replacing its second factor and its last
three factors. -/
theorem comp_comp_comp_eq_of_eq {C : Type*} [Category C] {P Q R S T U : C}
    (a : P ⟶ Q) (b b' : Q ⟶ R) (c : R ⟶ S) (d : S ⟶ T) (e : T ⟶ U) (t : R ⟶ U)
    (hb : b = b') (ht : c ≫ d ≫ e = t) :
    a ≫ (b ≫ c ≫ d) ≫ e = a ≫ b' ≫ t := by
  rw [← hb, ← ht]
  simp only [Category.assoc]

/-- Weighted sums of endomorphisms intertwined termwise by `h ≫ Φ` are intertwined by `h ≫ Φ`. -/
theorem comp_eq_comp_of_sum_eq {C : Type*} [Category C] [Preadditive C] {R : Type*} [Semiring R]
    [Linear R C] {A A' B : C} {ι : Type*} (s : Finset ι) (t : ι → R) (P : ι → (A ⟶ A))
    (P' : ι → (A' ⟶ A')) (Q : ι → (B ⟶ B)) (h : A ⟶ A') (Φ : A' ⟶ B) (Pc : A ⟶ A) (αf : A ⟶ B)
    (Ew : B ⟶ B) (hL : Pc = ∑ i ∈ s, t i • P i) (hα : αf = h ≫ Φ)
    (hR : Ew = ∑ i ∈ s, t i • Q i) (hP : ∀ i, P i ≫ h = h ≫ P' i)
    (hΦ : ∀ i, P' i ≫ Φ = Φ ≫ Q i) :
    Pc ≫ αf = αf ≫ Ew := by
  subst hL hα hR
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [reassoc_of% (hP i), hΦ i, Category.assoc]

/-- A functor applied to two presentations of the same endomorphism, transported along an
equality of objects. -/
theorem Functor.map_comp_map_eqToHom_of_heq {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {A A' : C} (h : A = A') (x : A ⟶ A) (x' : A' ⟶ A') (hx : HEq x x') :
    F.map x ≫ F.map (eqToHom h) = F.map (eqToHom h) ≫ F.map x' := by
  subst h
  cases hx
  simp

/-- Transporting a morphism along equalities of its source and target. -/
theorem eqToHom_comp_of_heq {C : Type*} [Category C] {A A' B B' : C} (hA : A = A') (hB : B = B')
    (x : A ⟶ B) (x' : A' ⟶ B') (hx : HEq x x') : eqToHom hA ≫ x' = x ≫ eqToHom hB := by
  subst hA hB
  cases hx
  simp

/-- `eqToHom_comp_of_heq`, followed by an arbitrary morphism. -/
theorem eqToHom_comp_of_heq_assoc {C : Type*} [Category C] {A A' B B' Z : C} (hA : A = A')
    (hB : B = B') (x : A ⟶ B) (x' : A' ⟶ B') (hx : HEq x x') (z : B' ⟶ Z) :
    eqToHom hA ≫ x' ≫ z = x ≫ eqToHom hB ≫ z := by
  subst hA hB
  cases hx
  simp

/-- A functor applied to two presentations of the same endomorphism, transported along an equality
of objects. -/
theorem Functor.map_comp_eqToHom_of_heq {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {A A' : C} (h : A = A') (x : A ⟶ A) (x' : A' ⟶ A') (hx : HEq x x') :
    F.map x ≫ eqToHom (congrArg F.obj h) = eqToHom (congrArg F.obj h) ≫ F.map x' := by
  subst h
  cases hx
  simp

/-- A functor applied to two presentations of the same morphism. -/
theorem Functor.map_heq_of_heq {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {A B A' B' : C} (hA : A = A') (hB : B = B') (x : A ⟶ B) (x' : A' ⟶ B') (hx : HEq x x') :
    HEq (F.map x) (F.map x') := by
  subst hA hB
  cases hx
  rfl

end CategoryTheory

namespace AlgebraicGeometry.ProEtale

open CondensedRing

attribute [local instance] Fintype.ofFinite

variable (k : Type u) [Field k] [Finite k] (l : ℕ) [Fact l.Prime]

set_option quotPrecheck false in
local notation "𝔸k" => affineLine k
set_option quotPrecheck false in
local notation "sk" => affineLine k ↘ Spec (CommRingCat.of k)

/-- Combining the base change intertwining with the comparison of the two models. -/
theorem _root_.CategoryTheory.comp_iso_intertwining {C : Type*} [Category C]
    {P₀ Q₀ Q₁ Q₃ : C} (bc : P₀ ⟶ Q₀) (e : Q₀ ⟶ Q₁) (βi : Q₃ ≅ Q₁) (τ' : P₀ ⟶ P₀) (D : Q₁ ⟶ Q₁)
    (S : Q₃ ⟶ Q₃) (h₁ : τ' ≫ bc ≫ e = bc ≫ e ≫ D) (h₂ : S ≫ βi.hom = βi.hom ≫ D) :
    bc ≫ e ≫ βi.inv ≫ S = τ' ≫ bc ≫ e ≫ βi.inv := by
  have h₃ : βi.inv ≫ S = D ≫ βi.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h₂, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h₃, reassoc_of% h₁]

/-- The underlying morphism of the base change isomorphism along the Artin–Schreier map. -/
theorem artinSchreier_baseChange_app_hom_f :
    ((lowerStarGeometricFiberWeilBaseChange (upperStarWeilCompatible (Profinite.padicAlgClRingObj l) (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k)) (comp_over (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k)) (Spec (.of k))))).app
        (artinSchreierRegular (Profinite.padicAlgClRingObj l) k)).hom.f =
      (lowerStarBaseChange (Profinite.padicAlgClRingObj l) (Scheme.Hom.isPullback_geometricFiberMap (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k)) (comp_over (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k)) (Spec (.of k)))).flip.toCommSq).app (artinSchreierRegular (Profinite.padicAlgClRingObj l) k) :=
  lowerStarGeometricFiberWeilBaseChange_app_forget (Profinite.padicAlgClRingObj l)
    (upperStarWeilCompatible (Profinite.padicAlgClRingObj l) (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k)) (comp_over (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k)) (Spec (.of k)))) (artinSchreierRegular (Profinite.padicAlgClRingObj l) k)

omit [Finite k] [Fact l.Prime] in
/-- Pushforwards of pro-étale Weil sheaves along equal morphisms agree. -/
theorem _root_.AlgebraicGeometry.ProEtaleWeilSheaf.lowerStar_obj_congr {X Y : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))] [Y.Over (Spec (CommRingCat.of k))] [Finite k]
    [Fact l.Prime] {φ ψ : X ⟶ Y} [φ.IsOver (Spec (CommRingCat.of k))]
    [ψ.IsOver (Spec (CommRingCat.of k))] (h : φ = ψ) (A : ProEtaleWeilSheaf k l X) :
    (ProEtaleWeilSheaf.lowerStar k l φ).obj A = (ProEtaleWeilSheaf.lowerStar k l ψ).obj A := by
  subst h
  rfl

/-- The two Artin–Schreier maps of `𝔸¹_k` agree. -/
theorem artinSchreierMap_eq_affineLine_artinSchreierMap :
    (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k)) = affineLine.artinSchreierMap k := rfl

/-- The pushforward of the constant Weil sheaf along `AS_q` is `AS_* ℚ̄_ℓ`. -/
theorem lowerStar_adicConstant_eq_artinSchreierPushforward [Fact (ringChar k ≠ l)] :
    (ProEtaleWeilSheaf.lowerStar k l (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))).obj (ProEtaleWeilSheaf.adicConstant k l (AffineSpace PUnit (Spec (.of k)))) =
      (WeilSheaf.objectProperty k l (affineLine k)).ι.obj (WeilSheaf.artinSchreierPushforward k l) :=
  (ProEtaleWeilSheaf.lowerStar_obj_congr k l (artinSchreierMap_eq_affineLine_artinSchreierMap k) _).trans
    rfl

/-- The condensed model of `AS_* ℚ̄_ℓ`, computed on `𝔸(PUnit; Spec k)` or on `affineLine k`. -/
theorem toCondensed_lowerStar_adicConstant_eq [Fact (ringChar k ≠ l)] :
    (ProEtaleWeilSheaf.toCondensed k l (AffineSpace PUnit (Spec (.of k)))).obj
        ((ProEtaleWeilSheaf.lowerStar k l (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))).obj (ProEtaleWeilSheaf.adicConstant k l (AffineSpace PUnit (Spec (.of k))))) =
      (ProEtaleWeilSheaf.toCondensed k l (affineLine k)).obj
        ((WeilSheaf.objectProperty k l (affineLine k)).ι.obj (WeilSheaf.artinSchreierPushforward k l)) :=
  (rfl : (ProEtaleWeilSheaf.toCondensed k l (AffineSpace PUnit (Spec (.of k)))).obj
        ((ProEtaleWeilSheaf.lowerStar k l (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))).obj (ProEtaleWeilSheaf.adicConstant k l (AffineSpace PUnit (Spec (.of k))))) =
      (ProEtaleWeilSheaf.toCondensed k l (affineLine k)).obj
        ((ProEtaleWeilSheaf.lowerStar k l (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))).obj (ProEtaleWeilSheaf.adicConstant k l (AffineSpace PUnit (Spec (.of k)))))).trans
    (congrArg (ProEtaleWeilSheaf.toCondensed k l (affineLine k)).obj
      (lowerStar_adicConstant_eq_artinSchreierPushforward k l))

set_option quotPrecheck false in
/-- The comparison `E (ĀS_* ℚ̄_ℓ) ≅ ĀS_* ℚ̲̄_ℓ`. -/
local notation "βAS" =>
  ((adicLowerStarCompCondensedModIso l (affineLine.geometricArtinSchreierMap k)).app
      (AdicSheaf.unit l (affineLine k ↘ Spec (CommRingCat.of k)).geometricFiber) ≪≫
    (CondensedRing.lowerStar (Profinite.padicAlgClRingObj l) (affineLine.geometricArtinSchreierMap k)).mapIso
      (adicSheafEquivCondensedModUnitIso l (affineLine k ↘ Spec (CommRingCat.of k)).geometricFiber))

set_option quotPrecheck false in
/-- The descent description `p^* Λ ≅ E ℚ̄_ℓ` of the constant sheaf on `𝔸¹_{k̄}`. -/
local notation "δAS" =>
  ((geometricFiberWeilLowerStar (Profinite.padicAlgClRingObj l) ((AffineSpace PUnit (Spec (.of k))) ↘ Spec (.of k))).mapIso (eqToIso rfl) ≪≫
    (ProEtaleWeilSheaf.toCondensedAdicConstantDescentIso k l (AffineSpace PUnit (Spec (.of k)))).symm)

set_option quotPrecheck false in
/-- The comparison `α₀ : p^* AS_* Λ ≅ E (AS_* ℚ̄_ℓ)` of condensed Weil objects. -/
local notation "α₀AS" =>
  ((asIso (lowerStarGeometricFiberWeilBaseChange (upperStarWeilCompatible (Profinite.padicAlgClRingObj l) (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k)) (comp_over (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k)) (Spec (.of k)))))).app
      (artinSchreierRegular (Profinite.padicAlgClRingObj l) k) ≪≫
    (geometricFiberMapWeilLowerStar (Profinite.padicAlgClRingObj l) (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k)) (comp_over (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k)) (Spec (.of k)))).mapIso
      δAS ≪≫
    ((ProEtaleWeilSheaf.lowerStarCompToCondensedIso k l (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))).app
      (ProEtaleWeilSheaf.adicConstant k l (AffineSpace PUnit (Spec (.of k))))).symm)

set_option quotPrecheck false in
/-- **The comparison of the Artin–Schreier pushforwards** `α : p^* AS_* Λ ≅ E (AS_* ℚ̄_ℓ)`. -/
local notation "αAS" =>
  ((geometricFiberWeilLowerStar (Profinite.padicAlgClRingObj l) ((AffineSpace PUnit (Spec (.of k))) ↘ Spec (.of k))).mapIso
      (eqToIso (condensedArtinSchreierPushforward_eq (Profinite.padicAlgClRingObj l) k)) ≪≫
    α₀AS ≪≫ eqToIso (toCondensed_lowerStar_adicConstant_eq k l))

/-- The part of `α` after the base change, compared with `ĀS_*(ε⁻¹) ≫ β⁻¹`. -/
theorem artinSchreierPushforwardWeilIso_tail [Fact (ringChar k ≠ l)] :
    (CondensedRing.lowerStar (Profinite.padicAlgClRingObj l) (geometricArtinSchreierMapOfCard k)).map
        (δAS).hom.hom.f ≫
      ((ProEtaleWeilSheaf.lowerStarCompToCondensedIso k l (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))).inv.app
          (ProEtaleWeilSheaf.adicConstant k l (AffineSpace PUnit (Spec (.of k))))).hom.f ≫
      eqToHom (congrArg Endofunctor.IsoAlgebra.carrier (toCondensed_lowerStar_adicConstant_eq k l)) =
    (CondensedRing.lowerStar (Profinite.padicAlgClRingObj l) (geometricArtinSchreierMapOfCard k)).map
        (artinSchreierUnitIso (Profinite.padicAlgClRingObj l) k).inv ≫
      (βAS).inv := by
  rw [show (δAS).hom.hom.f =
      ((Endofunctor.IsoAlgebra.forget _).mapIso δAS).hom from rfl]
  erw [forget_mapIso_geometricFiberWeilLowerStar_eqToIso_trans_symm_hom]
  erw [ProEtaleWeilSheaf.toCondensedAdicConstantDescentIso_inv_hom_f]
  erw [Functor.map_comp, Functor.map_comp]
  simp only [eqToHom_map]
  have hx : HEq ((CondensedRing.lowerStar (Profinite.padicAlgClRingObj l) (geometricArtinSchreierMapOfCard k)).map
        (artinSchreierUnitIso (Profinite.padicAlgClRingObj l) k).inv)
      ((CondensedRing.lowerStar (Profinite.padicAlgClRingObj l) (geometricArtinSchreierMapOfCard k)).map
        (Functor.Monoidal.εIso (CondensedRing.upperStar (Profinite.padicAlgClRingObj l) ((AffineSpace PUnit (Spec (.of k))) ↘ Spec (.of k)).geometricFiberProj)).inv) :=
    Functor.map_heq_of_heq _ rfl rfl _ _ HEq.rfl
  simp only [Category.assoc]
  erw [← Category.assoc (eqToHom _), eqToHom_comp_of_heq _ rfl _ _ hx]
  rfl

/-- **The underlying morphism of `α`**: transport of the regular module, base change, `ĀS_*` of
the unit comparison `ε⁻¹`, and `β⁻¹`. -/
theorem artinSchreierPushforwardWeilIso_hom_hom_f [Fact (ringChar k ≠ l)] :
    (αAS).hom.hom.f =
      (CondensedRing.upperStar (Profinite.padicAlgClRingObj l) ((AffineSpace PUnit (Spec (.of k))) ↘ Spec (.of k)).geometricFiberProj).map
          (eqToHom (condensedArtinSchreierPushforward_eq (Profinite.padicAlgClRingObj l) k)) ≫
        (lowerStarBaseChange (Profinite.padicAlgClRingObj l) (Scheme.Hom.isPullback_geometricFiberMap (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k)) (comp_over (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k)) (Spec (.of k)))).flip.toCommSq).app (artinSchreierRegular (Profinite.padicAlgClRingObj l) k) ≫
        (CondensedRing.lowerStar (Profinite.padicAlgClRingObj l) (geometricArtinSchreierMapOfCard k)).map
          (artinSchreierUnitIso (Profinite.padicAlgClRingObj l) k).inv ≫
        (βAS).inv := by
  rw [show (αAS).hom.hom.f = ((Endofunctor.IsoAlgebra.forget _).mapIso αAS).hom from rfl]
  simp only [Functor.mapIso_trans, Iso.trans_hom,
    Endofunctor.IsoAlgebra.forget_mapIso_asIso_app_hom,
    forget_mapIso_geometricFiberMapWeilLowerStar_mapIso_hom,
    forget_mapIso_geometricFiberWeilLowerStar_mapIso_hom, eqToIso.hom,
    Endofunctor.IsoAlgebra.forget_mapIso_eqToIso_hom]
  exact CategoryTheory.comp_comp_comp_eq_of_eq _ _ _ _ _ _ _
    (artinSchreier_baseChange_app_hom_f k l) (artinSchreierPushforwardWeilIso_tail k l)

/-- The Weil translation on `ĀS_* ℚ̄_ℓ` corresponds to the regular deck endomorphism of the geometric
translation, written with the base change of the translation `σ_c` of `𝔸¹_k`. -/
theorem map_artinSchreierTranslationSheafHom_comp_artinSchreierPushforwardCondensedIso_hom'
    (c : k) :
    (adicSheafEquivCondensedMod l (affineLine k ↘ Spec (CommRingCat.of k)).geometricFiber).functor.map (artinSchreierTranslationSheafHom l c) ≫
        (βAS).hom =
      (βAS).hom ≫
        (CondensedRing.regularDeckEnd (Profinite.padicAlgClRingObj l) (geometricArtinSchreierMapOfCard k)
          (geometricArtinSchreierTranslation k c)
          (geometricArtinSchreierTranslation_comp k c)).asHom := by
  have hD : (CondensedRing.regularDeckEnd (Profinite.padicAlgClRingObj l) (affineLine.geometricArtinSchreierMap k)
          (affineLine.geometricTranslationIso k c).hom
          (affineLine.geometricTranslation_comp_artinSchreierMap k c)).asHom =
      (CondensedRing.regularDeckEnd (Profinite.padicAlgClRingObj l) (geometricArtinSchreierMapOfCard k)
          (geometricArtinSchreierTranslation k c)
          (geometricArtinSchreierTranslation_comp k c)).asHom := rfl
  rw [← hD]
  exact map_artinSchreierTranslationSheafHom_comp_artinSchreierPushforwardCondensedIso_hom k l c

/-- **Translations on the two Artin–Schreier pushforwards, on underlying sheaves.** -/
theorem artinSchreier_translation_underlying (c : k) :
    (lowerStarBaseChange (Profinite.padicAlgClRingObj l) (Scheme.Hom.isPullback_geometricFiberMap (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k)) (comp_over (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k)) (Spec (.of k)))).flip.toCommSq).app (artinSchreierRegular (Profinite.padicAlgClRingObj l) k) ≫ (CondensedRing.lowerStar (Profinite.padicAlgClRingObj l) (geometricArtinSchreierMapOfCard k)).map (artinSchreierUnitIso (Profinite.padicAlgClRingObj l) k).inv ≫ (βAS).inv ≫
      (adicSheafEquivCondensedMod l (affineLine k ↘ Spec (CommRingCat.of k)).geometricFiber).functor.map (artinSchreierTranslationSheafHom l c) =
    (CondensedRing.upperStar (Profinite.padicAlgClRingObj l) (AffineSpace PUnit (Spec (.of k)) ↘ Spec (.of k)).geometricFiberProj).map
        (X := (CondensedRing.lowerStar (Profinite.padicAlgClRingObj l) (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))).obj (artinSchreierRegular (Profinite.padicAlgClRingObj l) k))
        (Y := (CondensedRing.lowerStar (Profinite.padicAlgClRingObj l) (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))).obj (artinSchreierRegular (Profinite.padicAlgClRingObj l) k))
        (condensedArtinSchreierTranslationAction (Profinite.padicAlgClRingObj l) k c).asHom ≫ (lowerStarBaseChange (Profinite.padicAlgClRingObj l) (Scheme.Hom.isPullback_geometricFiberMap (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k)) (comp_over (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k)) (Spec (.of k)))).flip.toCommSq).app (artinSchreierRegular (Profinite.padicAlgClRingObj l) k) ≫ (CondensedRing.lowerStar (Profinite.padicAlgClRingObj l) (geometricArtinSchreierMapOfCard k)).map (artinSchreierUnitIso (Profinite.padicAlgClRingObj l) k).inv ≫ (βAS).inv :=
  CategoryTheory.comp_iso_intertwining _ _ βAS _
    (CondensedRing.regularDeckEnd (Profinite.padicAlgClRingObj l) (geometricArtinSchreierMapOfCard k)
          (geometricArtinSchreierTranslation k c)
          (geometricArtinSchreierTranslation_comp k c)).asHom _
    (condensedArtinSchreierTranslationAction_baseChange_named (Profinite.padicAlgClRingObj l) k c)
    (map_artinSchreierTranslationSheafHom_comp_artinSchreierPushforwardCondensedIso_hom' k l c)




omit [Finite k] [Fact l.Prime] in
/-- Pushforward of condensed module objects is linear over the global sections of the coefficient
ring, acting through pullback from the point. -/
theorem _root_.AlgebraicGeometry.ProEtale.CondensedRing.linear_lowerStar_globalSections
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] {X Y : Scheme.{u}} (f : X ⟶ Y) :
    letI := Mod.linearOfRingHom (MonObj.Γ.mapFunctor (upperStarFromPoint X) (R := Λ))
    letI := Mod.linearOfRingHom (MonObj.Γ.mapFunctor (upperStarFromPoint Y) (R := Λ))
    (CondensedRing.lowerStar Λ f).Linear (MonObj.Γ Λ) := by
  apply Mod.linear_mapMod_comp_comap
    (R := condensedRingObj Λ X) (S := condensedRingObj Λ Y)
    (lowerStar Ab.{u + 1} f) (condensedPushforwardHom Λ f)
    (MonObj.Γ.mapFunctor (upperStarFromPoint X))
    (MonObj.Γ.mapFunctor (upperStarFromPoint Y))
  intro a
  simp only [MonObj.Γ.mapFunctor_hom, condensedPushforwardHom,
    Adjunction.unitAlgHom, Category.assoc]
  exact (upperStarLowerStarAdjunction Ab.{u + 1} f).ε_comp_map_comp_unit_app_comp_map
    (upperStarFromPoint Y) (upperStarFromPoint X) (upperStarFromPointComp f).hom a.hom

omit [Finite k] in
/-- **The model equivalence is `ℚ̄_ℓ`-linear on pushforwards of the constant sheaf**: multiplication
by `b ∈ ℚ̄_ℓ` on `f_* ℚ̄_ℓ` corresponds to the action of the constant global section `b`. -/
theorem adicSheafEquivCondensedMod_map_smul_lowerStar_unit {X Y : Scheme.{u}} (f : Y ⟶ X)
    (b : PadicAlgCl l) :
    letI := Mod.linearOfRingHom
      (MonObj.Γ.mapFunctor (upperStarFromPoint X) (R := Profinite.padicAlgClRingObj l))
    (adicSheafEquivCondensedMod l X).functor.map
        (AdicSheaf.smul (ULift.up b) ((f)_*ᵃ[l].obj (AdicSheaf.unit l Y))) =
      Profinite.PadicAlgCl.constRingHom l b • 𝟙 _ := by
  let := Mod.linearOfRingHom
    (MonObj.Γ.mapFunctor (upperStarFromPoint X) (R := Profinite.padicAlgClRingObj l))
  let := Mod.linearOfRingHom
    (MonObj.Γ.mapFunctor (upperStarFromPoint Y) (R := Profinite.padicAlgClRingObj l))
  have := CondensedRing.linear_lowerStar_globalSections (Profinite.padicAlgClRingObj l) f
  have h2 := adicSheafEquivCondensedModUnitIso_inv_comp_map_smul_comp_hom Y b
  have hc : CondensedRing.constRingHom (Profinite.padicAlgClRingObj l)
      (Profinite.PadicAlgCl.constRingHom l) Y b =
        MonObj.Γ.mapFunctor (upperStarFromPoint Y) (Profinite.PadicAlgCl.constRingHom l b) := rfl
  rw [hc, Mod.regularEndRingHom_eq_smul] at h2
  have h3 : (adicSheafEquivCondensedMod l Y).functor.map
      (AdicSheaf.smul (ULift.up b) (AdicSheaf.unit l Y)) =
        Profinite.PadicAlgCl.constRingHom l b • 𝟙 _ := by
    have e : (adicSheafEquivCondensedMod l Y).functor.map
        (AdicSheaf.smul (ULift.up b) (AdicSheaf.unit l Y)) =
        (adicSheafEquivCondensedModUnitIso l Y).hom ≫
          ((adicSheafEquivCondensedModUnitIso l Y).inv ≫
            (adicSheafEquivCondensedMod l Y).functor.map
              (AdicSheaf.smul (ULift.up b) (AdicSheaf.unit l Y)) ≫
            (adicSheafEquivCondensedModUnitIso l Y).hom) ≫
          (adicSheafEquivCondensedModUnitIso l Y).inv := by
      simp only [Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [e, h2, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id]
  have h1 := (adicLowerStarCompCondensedModIso l f).hom.naturality
    (AdicSheaf.smul (ULift.up b) (AdicSheaf.unit l Y))
  simp only [Functor.comp_map] at h1
  rw [← AdicSheaf.adicLowerStar_map_smul]
  rw [← cancel_mono ((adicLowerStarCompCondensedModIso l f).hom.app (AdicSheaf.unit l Y)), h1, h3,
    Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp]
  erw [Category.comp_id]


omit [Finite k] in
/-- Multiplication by `b ∈ ℚ̄_ℓ` on `f_* ℚ̄_ℓ` followed by a morphism, in the condensed model. -/
theorem adicSheafEquivCondensedMod_map_smul_lowerStar_unit_comp {X Y : Scheme.{u}} (f : Y ⟶ X)
    (b : PadicAlgCl l) {D : AdicSheaf l X} (g : (f)_*ᵃ[l].obj (AdicSheaf.unit l Y) ⟶ D) :
    letI := Mod.linearOfRingHom
      (MonObj.Γ.mapFunctor (upperStarFromPoint X) (R := Profinite.padicAlgClRingObj l))
    (adicSheafEquivCondensedMod l X).functor.map
        (AdicSheaf.smul (ULift.up b) ((f)_*ᵃ[l].obj (AdicSheaf.unit l Y)) ≫ g) =
      Profinite.PadicAlgCl.constRingHom l b • (adicSheafEquivCondensedMod l X).functor.map g := by
  let := Mod.linearOfRingHom
    (MonObj.Γ.mapFunctor (upperStarFromPoint X) (R := Profinite.padicAlgClRingObj l))
  rw [CategoryTheory.Functor.map_comp, adicSheafEquivCondensedMod_map_smul_lowerStar_unit,
    Linear.smul_comp, Category.id_comp]

/-- **The projector `e_ψ` in the condensed model**: `E(e_ψ) = ∑_c q⁻¹ ψ(-c) E(σ_c)`. -/
theorem toCondensed_map_artinSchreierIdempotent_hom_f [Fact (ringChar k ≠ l)]
    (ψ : AddChar k (PadicAlgCl l)) :
    letI := Mod.linearOfRingHom (MonObj.Γ.mapFunctor
      (upperStarFromPoint (affineLine k ↘ Spec (CommRingCat.of k)).geometricFiber)
      (R := Profinite.padicAlgClRingObj l))
    ((ProEtaleWeilSheaf.toCondensed k l (affineLine k)).map
        ((WeilSheaf.objectProperty k l (affineLine k)).ι.map
          (WeilSheaf.artinSchreierIdempotent ψ))).hom.f =
      ∑ c : k, Profinite.PadicAlgCl.constRingHom l ((Nat.card k : PadicAlgCl l)⁻¹ * ψ (-c)) •
        (adicSheafEquivCondensedMod l
          (affineLine k ↘ Spec (CommRingCat.of k)).geometricFiber).functor.map
            (artinSchreierTranslationSheafHom l c) := by
  let := Mod.linearOfRingHom (MonObj.Γ.mapFunctor
      (upperStarFromPoint (affineLine k ↘ Spec (CommRingCat.of k)).geometricFiber)
      (R := Profinite.padicAlgClRingObj l))
  have h : ((ProEtaleWeilSheaf.toCondensed k l (affineLine k)).map
        ((WeilSheaf.objectProperty k l (affineLine k)).ι.map
          (WeilSheaf.artinSchreierIdempotent ψ))).hom.f =
      (adicSheafEquivCondensedMod l
          (affineLine k ↘ Spec (CommRingCat.of k)).geometricFiber).functor.map
        (((WeilSheaf.objectProperty k l (affineLine k)).ι ⋙ Endofunctor.IsoAlgebra.forget _).map
          (WeilSheaf.artinSchreierIdempotent ψ)) := rfl
  rw [h]
  rw [WeilSheaf.artinSchreierIdempotent]
  refine (congrArg (adicSheafEquivCondensedMod l
      (affineLine k ↘ Spec (CommRingCat.of k)).geometricFiber).functor.map
    (CategoryTheory.Functor.map_sum ((WeilSheaf.objectProperty k l (affineLine k)).ι ⋙
      Endofunctor.IsoAlgebra.forget _) _ _)).trans ?_
  refine (CategoryTheory.Functor.map_sum _ _ _).trans ?_
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  exact adicSheafEquivCondensedMod_map_smul_lowerStar_unit_comp l
    (affineLine.geometricArtinSchreierMap k) _ (artinSchreierTranslationSheafHom l c)

/-- **The condensed projector after pullback to the geometric fibre**:
`p^* P_ψ = ∑_a q⁻¹ ψ(-a) p^* τ_a`. -/
theorem upperStar_map_condensedArtinSchreierProjector (ψ : AddChar k (PadicAlgCl l)) :
    letI := Mod.linearOfRingHom (MonObj.Γ.mapFunctor
      (upperStarFromPoint ((AffineSpace PUnit (Spec (.of k))) ↘ Spec (.of k)).geometricFiber)
      (R := Profinite.padicAlgClRingObj l))
    (CondensedRing.upperStar (Profinite.padicAlgClRingObj l)
        ((AffineSpace PUnit (Spec (.of k))) ↘ Spec (.of k)).geometricFiberProj).map
        (condensedArtinSchreierProjector (Profinite.padicAlgClRingObj l) k
          ((Profinite.PadicAlgCl.constRingHom l).toMonoidHom.compAddChar ψ)).asHom =
      ∑ a : k, Profinite.PadicAlgCl.constRingHom l ((Nat.card k : PadicAlgCl l)⁻¹ * ψ (-a)) •
        (CondensedRing.upperStar (Profinite.padicAlgClRingObj l)
          ((AffineSpace PUnit (Spec (.of k))) ↘ Spec (.of k)).geometricFiberProj).map
          (condensedArtinSchreierTranslationAction (Profinite.padicAlgClRingObj l) k a).asHom := by
  let := Mod.linearOfRingHom (MonObj.Γ.mapFunctor
      (upperStarFromPoint ((AffineSpace PUnit (Spec (.of k))) ↘ Spec (.of k)).geometricFiber)
      (R := Profinite.padicAlgClRingObj l))
  let := Mod.linearOfRingHom (MonObj.Γ.mapFunctor (upperStarFromPoint (AffineSpace PUnit (Spec (.of k))))
      (R := Profinite.padicAlgClRingObj l))
  let : (CondensedRing.upperStar (Profinite.padicAlgClRingObj l)
      ((AffineSpace PUnit (Spec (.of k))) ↘ Spec (.of k)).geometricFiberProj).Linear
        (MonObj.Γ (Profinite.padicAlgClRingObj l)) :=
    condensedModulePullback_linear (Profinite.padicAlgClRingObj l) _
  have hq : (Nat.card k : PadicAlgCl l) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  let φ := Profinite.PadicAlgCl.constRingHom l
  have hc : ((Fintype.card k : ℕ) : MonObj.Γ (Profinite.padicAlgClRingObj l)) =
      φ (Nat.card k : PadicAlgCl l) := by
    rw [map_natCast, Nat.card_eq_fintype_card]
  let : Invertible ((Fintype.card k : ℕ) : MonObj.Γ (Profinite.padicAlgClRingObj l)) :=
    { invOf := φ ((Nat.card k : PadicAlgCl l)⁻¹)
      invOf_mul_self := by rw [hc, ← RingHom.map_mul, inv_mul_cancel₀ hq, RingHom.map_one]
      mul_invOf_self := by rw [hc, ← RingHom.map_mul, mul_inv_cancel₀ hq, RingHom.map_one] }
  rw [condensedArtinSchreierProjector_eq_sum, End.sum_asHom, CategoryTheory.Functor.map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [End.smul_asHom, CategoryTheory.Functor.map_smul, RingHom.map_mul]
  rfl


/-- **The comparison `α` intertwines the two character projectors, on underlying sheaves.** -/
theorem artinSchreierPushforwardWeilIso_projector_hom_f [Fact (ringChar k ≠ l)]
    (ψ : AddChar k (PadicAlgCl l)) :
    (CondensedRing.upperStar (Profinite.padicAlgClRingObj l)
        ((AffineSpace PUnit (Spec (.of k))) ↘ Spec (.of k)).geometricFiberProj).map
        (condensedArtinSchreierProjector (Profinite.padicAlgClRingObj l) k
          ((Profinite.PadicAlgCl.constRingHom l).toMonoidHom.compAddChar ψ)).asHom ≫
        (αAS).hom.hom.f =
      (αAS).hom.hom.f ≫
        ((ProEtaleWeilSheaf.toCondensed k l (affineLine k)).map
          ((WeilSheaf.objectProperty k l (affineLine k)).ι.map
            (WeilSheaf.artinSchreierIdempotent ψ))).hom.f := by
  let := Mod.linearOfRingHom (MonObj.Γ.mapFunctor
      (upperStarFromPoint ((AffineSpace PUnit (Spec (.of k))) ↘ Spec (.of k)).geometricFiber)
      (R := Profinite.padicAlgClRingObj l))
  exact CategoryTheory.comp_eq_comp_of_sum_eq Finset.univ
    (fun a ↦ Profinite.PadicAlgCl.constRingHom l ((Nat.card k : PadicAlgCl l)⁻¹ * ψ (-a)))
    (fun a ↦ (CondensedRing.upperStar (Profinite.padicAlgClRingObj l)
        ((AffineSpace PUnit (Spec (.of k))) ↘ Spec (.of k)).geometricFiberProj).map
          (condensedArtinSchreierTranslationAction (Profinite.padicAlgClRingObj l) k a).asHom)
    (fun a ↦ (CondensedRing.upperStar (Profinite.padicAlgClRingObj l)
        ((AffineSpace PUnit (Spec (.of k))) ↘ Spec (.of k)).geometricFiberProj).map
        (X := (CondensedRing.lowerStar (Profinite.padicAlgClRingObj l) (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))).obj (artinSchreierRegular (Profinite.padicAlgClRingObj l) k))
        (Y := (CondensedRing.lowerStar (Profinite.padicAlgClRingObj l) (AffineSpace.artinSchreierMap PUnit (Spec (.of k)) (Fintype.card k))).obj (artinSchreierRegular (Profinite.padicAlgClRingObj l) k))
          (condensedArtinSchreierTranslationAction (Profinite.padicAlgClRingObj l) k a).asHom)
    (fun a ↦ (adicSheafEquivCondensedMod l
          (affineLine k ↘ Spec (CommRingCat.of k)).geometricFiber).functor.map
            (artinSchreierTranslationSheafHom l a))
    _ _ _ _ _
    (upperStar_map_condensedArtinSchreierProjector k l ψ)
    (artinSchreierPushforwardWeilIso_hom_hom_f k l)
    (toCondensed_map_artinSchreierIdempotent_hom_f k l ψ)
    (fun a ↦ CategoryTheory.Functor.map_comp_map_eqToHom_of_heq _
      (condensedArtinSchreierPushforward_eq (Profinite.padicAlgClRingObj l) k) _ _ HEq.rfl)
    (fun a ↦ by
      have h := (artinSchreier_translation_underlying k l a).symm
      simp only [Category.assoc] at h ⊢
      exact h)


/-- **The comparison `α` intertwines the two character projectors.** -/
theorem artinSchreierPushforwardWeilIso_projector [Fact (ringChar k ≠ l)]
    (ψ : AddChar k (PadicAlgCl l)) :
    (geometricFiberWeilLowerStar (Profinite.padicAlgClRingObj l)
        ((AffineSpace PUnit (Spec (.of k))) ↘ Spec (.of k))).map
        (condensedArtinSchreierProjector (Profinite.padicAlgClRingObj l) k
          ((Profinite.PadicAlgCl.constRingHom l).toMonoidHom.compAddChar ψ)).asHom ≫
        (αAS).hom =
      (αAS).hom ≫
        (ProEtaleWeilSheaf.toCondensed k l (affineLine k)).map
          ((WeilSheaf.objectProperty k l (affineLine k)).ι.map
            (WeilSheaf.artinSchreierIdempotent ψ)) :=
  ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext
    (artinSchreierPushforwardWeilIso_projector_hom_f k l ψ))


open CategoryTheory.Limits in
/-- **The geometric fibre of the condensed Artin–Schreier sheaf**: the condensed Weil object
`p^* ℒ_ψ` of the arithmetic character sheaf is the condensed model of the Weil sheaf `ℒ_ψ`. -/
theorem condensedArtinSchreierSheaf_weil_comparison [Fact (ringChar k ≠ l)]
    (ψ : AddChar k (PadicAlgCl l)) :
    Nonempty ((geometricFiberWeilLowerStar (Profinite.padicAlgClRingObj l)
        ((AffineSpace PUnit (Spec (.of k))) ↘ Spec (.of k))).obj
        (condensedArtinSchreierSheaf (Profinite.padicAlgClRingObj l) k
          ((Profinite.PadicAlgCl.constRingHom l).toMonoidHom.compAddChar ψ)) ≅
      (ProEtaleWeilSheaf.toCondensed k l (affineLine k)).obj
        ((WeilSheaf.objectProperty k l (affineLine k)).ι.obj
          (image (WeilSheaf.artinSchreierIdempotent ψ) : WeilSheaf k l (affineLine k)))) := by
  have := ObjectProperty.preservesKernels_ι (WeilSheaf.objectProperty k l (affineLine k))
    (cokernel.π (WeilSheaf.artinSchreierIdempotent ψ))
  have := ObjectProperty.preservesCokernels_ι (WeilSheaf.objectProperty k l (affineLine k))
    (WeilSheaf.artinSchreierIdempotent ψ)
  have : PreservesLimitsOfSize.{0, 0} (ProEtaleWeilSheaf.toCondensed k l (affineLine k)) :=
    inferInstance
  have : PreservesColimitsOfSize.{0, 0} (ProEtaleWeilSheaf.toCondensed k l (affineLine k)) :=
    inferInstance
  exact ⟨(PreservesImage.iso _ _).symm ≪≫ image.compIso _ (αAS).hom ≪≫
    image.eqToIso (artinSchreierPushforwardWeilIso_projector k l ψ) ≪≫
    asIso (image.preComp (αAS).hom _) ≪≫ (Abelian.imageIsoImage _).symm ≪≫
    (@Abelian.PreservesImage.iso _ _ _ _ _ _ ((WeilSheaf.objectProperty k l (affineLine k)).ι ⋙
      ProEtaleWeilSheaf.toCondensed k l (affineLine k)) _ _ _
      (WeilSheaf.artinSchreierIdempotent ψ) _ _ _
      (@Limits.comp_preservesLimit _ _ _ _ _ _ _ _ _ _ _ (ObjectProperty.preservesKernels_ι _ _)
        inferInstance) _ _).symm ≪≫
    ((WeilSheaf.objectProperty k l (affineLine k)).ι ⋙
      ProEtaleWeilSheaf.toCondensed k l (affineLine k)).mapIso (Abelian.imageIsoImage _)⟩


open CategoryTheory.Limits in
/-- **The comparison isomorphism of the two Artin–Schreier character sheaves** on the geometric
fibre of `𝔸¹_k`: an isomorphism of condensed Weil objects between `p^* ℒ_ψ` of the arithmetic
character sheaf and the condensed model of the Weil character sheaf `ℒ_ψ`, chosen from
`condensedArtinSchreierSheaf_weil_comparison`. -/
noncomputable def condensedArtinSchreierSheafWeilIso [Fact (ringChar k ≠ l)]
    (ψ : AddChar k (PadicAlgCl l)) :
    (geometricFiberWeilLowerStar (Profinite.padicAlgClRingObj l)
        ((AffineSpace PUnit (Spec (.of k))) ↘ Spec (.of k))).obj
        (condensedArtinSchreierSheaf (Profinite.padicAlgClRingObj l) k
          ((Profinite.PadicAlgCl.constRingHom l).toMonoidHom.compAddChar ψ)) ≅
      (ProEtaleWeilSheaf.toCondensed k l (affineLine k)).obj
        ((WeilSheaf.objectProperty k l (affineLine k)).ι.obj
          (image (WeilSheaf.artinSchreierIdempotent ψ) : WeilSheaf k l (affineLine k))) :=
  (condensedArtinSchreierSheaf_weil_comparison k l ψ).some

end AlgebraicGeometry.ProEtale
