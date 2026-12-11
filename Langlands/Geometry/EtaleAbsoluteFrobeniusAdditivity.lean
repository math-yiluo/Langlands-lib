import Langlands.Geometry.EtaleAbsoluteFrobeniusNaturality
import Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

/-! # Additivity of the absolute Frobenius identification on étale sheaves -/

noncomputable section

namespace Langlands.Geometry.EtaleAbsoluteFrobenius

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open EtaleDirectImage EtaleInverseImage EtaleDerivedSections
open Langlands.Shimura.Coefficients

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {X : Scheme.{u}} {p : ℕ} (hp : p.Prime) (hX : (p : Γ(X, ⊤)) = 0)

/-- The identification `𝟭 ≅ (F_X)^{-1}` of the small étale site of `X` with its base change along
the absolute `pⁿ`-power Frobenius, through the relative Frobenius maps. -/
def siteIterateFrobeniusIso (n : ℕ) :
    𝟭 X.Etale ≅ etaleObjectPullback (X.iterateFrobenius hp hX n) :=
  (etaleObjectPullbackId X).symm ≪≫ Etale.overPullbackIterateFrobeniusIso hp hX n

theorem siteIterateFrobeniusIso_hom_app_left (n : ℕ) (U : X.Etale) :
    ((siteIterateFrobeniusIso hp hX n).hom.app U).left =
      Scheme.relativeIterateFrobenius hp hX n U.hom := by
  change inv (pullback.fst U.hom (𝟙 X)) ≫
      (pullback.fst U.hom (𝟙 X) ≫ Scheme.relativeIterateFrobenius hp hX n U.hom) = _
  simp

/-- The relative Frobenius maps are compatible with the iterates
`F^{(m + n)} = F^{(m)} ≫ F^{(n)}`, read through `U ×_{X, F^{(m+n)}} X ≅ (U ×_{X, F^{(n)}} X) ×_{X, F^{(m)}} X`. -/
theorem siteIterateFrobeniusIso_add (m n : ℕ) (U : X.Etale) :
    (siteIterateFrobeniusIso hp hX (m + n)).hom.app U ≫
        (etaleObjectPullbackCongr (Scheme.iterateFrobenius_add hp X hX m n)).hom.app U ≫
        (etaleObjectPullbackComp (X.iterateFrobenius hp hX n)
          (X.iterateFrobenius hp hX m)).hom.app U =
      (siteIterateFrobeniusIso hp hX n).hom.app U ≫
        (siteIterateFrobeniusIso hp hX m).hom.app
          ((etaleObjectPullback (X.iterateFrobenius hp hX n)).obj U) := by
  apply MorphismProperty.Over.Hom.ext
  change ((siteIterateFrobeniusIso hp hX (m + n)).hom.app U).left ≫
        ((etaleObjectPullbackCongr (Scheme.iterateFrobenius_add hp X hX m n)).hom.app U).left ≫
        ((etaleObjectPullbackComp (X.iterateFrobenius hp hX n)
          (X.iterateFrobenius hp hX m)).hom.app U).left =
      ((siteIterateFrobeniusIso hp hX n).hom.app U).left ≫
        ((siteIterateFrobeniusIso hp hX m).hom.app
          ((etaleObjectPullback (X.iterateFrobenius hp hX n)).obj U)).left
  rw [siteIterateFrobeniusIso_hom_app_left, siteIterateFrobeniusIso_hom_app_left,
    siteIterateFrobeniusIso_hom_app_left]
  change Scheme.relativeIterateFrobenius hp hX (m + n) U.hom ≫
      ((etaleObjectPullbackCongr (Scheme.iterateFrobenius_add hp X hX m n)).hom.app U).left ≫
      ((etaleObjectPullbackComp (X.iterateFrobenius hp hX n)
          (X.iterateFrobenius hp hX m)).hom.app U).left =
    Scheme.relativeIterateFrobenius hp hX n U.hom ≫
      Scheme.relativeIterateFrobenius hp hX m (pullback.snd U.hom (X.iterateFrobenius hp hX n))
  have hU : (p : Γ(U.left, ⊤)) = 0 := Scheme.IsOfCharacteristic.of_hom hX U.hom
  refine pullback.hom_ext (f := pullback.snd U.hom (X.iterateFrobenius hp hX n))
    (g := X.iterateFrobenius hp hX m) ?_ ?_
  · refine pullback.hom_ext (f := U.hom) (g := X.iterateFrobenius hp hX n) ?_ ?_
    · simp only [Category.assoc, etaleObjectPullbackComp_hom_fst_fst,
        etaleObjectPullbackCongr_hom_fst, Scheme.relativeIterateFrobenius_fst]
      rw [← Scheme.comp_iterateFrobenius hp (pullback.fst U.hom (X.iterateFrobenius hp hX n)) hU,
        Scheme.relativeIterateFrobenius_fst_assoc, add_comm m n]
      exact Scheme.iterateFrobenius_add hp U.left hU n m
    · simp only [Category.assoc, pullback.condition, etaleObjectPullbackComp_hom_snd_assoc,
        etaleObjectPullbackCongr_hom_snd_assoc, Scheme.relativeIterateFrobenius_snd_assoc]
  · simp only [Category.assoc, etaleObjectPullbackComp_hom_snd, etaleObjectPullbackCongr_hom_snd,
      Scheme.relativeIterateFrobenius_snd]

/-- `siteIterateFrobeniusIso_add`, solved for the iterate `m + n`. -/
theorem siteIterateFrobeniusIso_add_inv (m n : ℕ) (U : X.Etale) :
    (etaleObjectPullbackCongr (Scheme.iterateFrobenius_add hp X hX m n)).hom.app U ≫
        (etaleObjectPullbackComp (X.iterateFrobenius hp hX n)
          (X.iterateFrobenius hp hX m)).hom.app U ≫
        (etaleObjectPullback (X.iterateFrobenius hp hX m)).map
          ((siteIterateFrobeniusIso hp hX n).inv.app U) ≫
        (siteIterateFrobeniusIso hp hX m).inv.app U =
      (siteIterateFrobeniusIso hp hX (m + n)).inv.app U := by
  have h := siteIterateFrobeniusIso_add hp hX m n U
  have nat := (siteIterateFrobeniusIso hp hX m).hom.naturality
    ((siteIterateFrobeniusIso hp hX n).inv.app U)
  simp only [Functor.id_map] at nat
  rw [← cancel_epi ((siteIterateFrobeniusIso hp hX (m + n)).hom.app U), reassoc_of% h,
    Iso.hom_inv_id_app, ← reassoc_of% nat, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app]

variable (R : Type u) [CommRing R]

local notation "D[" g "]" => directImage g (ModuleCat R)
local notation "I[" g "]" => inverseImage g R
local notation "adj[" g "]" => inverseImageAdjunction g R

theorem directImageIterateFrobeniusIso_inv_app_hom_app (n : ℕ) (G : ModuleSheaf X R)
    (U : X.Etaleᵒᵖ) :
    ((directImageIterateFrobeniusIso hp n R hX).inv.app G).hom.app U =
      G.obj.map ((siteIterateFrobeniusIso hp hX n).inv.app U.unop).op := by
  simp only [directImageIterateFrobeniusIso, siteIterateFrobeniusIso, directImageId,
    Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, ObjectProperty.FullSubcategory.comp_hom,
    Functor.sheafPushforwardContinuousIso, Functor.sheafPushforwardContinuousId']
  change 𝟙 _ ≫ G.obj.map ((etaleObjectPullbackId X).hom.app U.unop).op ≫
      G.obj.map ((Etale.overPullbackIterateFrobeniusIso hp hX n).inv.app U.unop).op = _
  rw [Category.id_comp, ← G.obj.map_comp, ← op_comp]

/-- The identifications `(F^{(k)}_X)_* ≅ 𝟭` of direct images are compatible with the iterates
`F^{(m + n)} = F^{(m)} ≫ F^{(n)}`. -/
theorem directImageIterateFrobeniusIso_add_inv (m n : ℕ) :
    (directImageIterateFrobeniusIso hp (m + n) R hX).inv =
      (directImageIterateFrobeniusIso hp m R hX).inv ≫ (D[(X.iterateFrobenius hp hX m)]).rightUnitor.inv ≫
        whiskerLeft D[(X.iterateFrobenius hp hX m)] (directImageIterateFrobeniusIso hp n R hX).inv ≫
        (directImageComp (ModuleCat.{u} R) (X.iterateFrobenius hp hX n) (X.iterateFrobenius hp hX m)).hom ≫
        (directImageCongr (ModuleCat.{u} R) (Scheme.iterateFrobenius_add hp X hX m n)).inv := by
  apply NatTrans.ext
  funext G
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  simp only [NatTrans.comp_app, ObjectProperty.FullSubcategory.comp_hom, whiskerLeft_app,
    rightUnitor_inv_app, directImageIterateFrobeniusIso_inv_app_hom_app,
    directImageComp_hom_app_hom_app, directImageCongr_inv_app_hom_app, Category.id_comp]
  have e : (D[X.iterateFrobenius hp hX m].obj G).obj.map
      ((siteIterateFrobeniusIso hp hX n).inv.app (unop U)).op =
      G.obj.map ((etaleObjectPullback (X.iterateFrobenius hp hX m)).map
        ((siteIterateFrobeniusIso hp hX n).inv.app (unop U))).op := rfl
  rw [e]
  simp only [← Functor.map_comp, ← op_comp, Category.assoc]
  rw [siteIterateFrobeniusIso_add_inv]

theorem conjugateEquiv_inverseImageFrobeniusIso_hom (n : ℕ) :
    conjugateEquiv Adjunction.id adj[X.iterateFrobenius hp hX n]
      (inverseImageFrobeniusIso hp hX n R).hom =
        (directImageIterateFrobeniusIso hp n R hX).inv :=
  congrArg Iso.hom
    (Equiv.apply_symm_apply (conjugateIsoEquiv Adjunction.id adj[X.iterateFrobenius hp hX n])
      (directImageIterateFrobeniusIso hp n R hX).symm)

/-- **Additivity of the absolute Frobenius identification** `(F^{(k)}_X)^{-1} ≅ 𝟭` on étale
sheaves of modules: for `F^{(m + n)} = F^{(m)} ≫ F^{(n)}` it is the composite of the
identifications for `m` and `n`. -/
theorem inverseImageFrobeniusIso_add_hom (m n : ℕ) :
    (inverseImageFrobeniusIso hp hX (m + n) R).hom =
      (inverseImageCongr R (Scheme.iterateFrobenius_add hp X hX m n)).hom ≫
        (inverseImageComp R (X.iterateFrobenius hp hX n) (X.iterateFrobenius hp hX m)).inv ≫
        whiskerRight (inverseImageFrobeniusIso hp hX n R).hom I[(X.iterateFrobenius hp hX m)] ≫
        I[(X.iterateFrobenius hp hX m)].leftUnitor.hom ≫ (inverseImageFrobeniusIso hp hX m R).hom := by
  apply (conjugateEquiv Adjunction.id adj[X.iterateFrobenius hp hX (m + n)]).injective
  rw [← conjugateEquiv_comp _ adj[(X.iterateFrobenius hp hX m) ≫ (X.iterateFrobenius hp hX n)], ← conjugateEquiv_comp _ (adj[(X.iterateFrobenius hp hX n)].comp adj[(X.iterateFrobenius hp hX m)]),
    ← conjugateEquiv_comp _ (Adjunction.id.comp adj[(X.iterateFrobenius hp hX m)]), ← conjugateEquiv_comp _ adj[(X.iterateFrobenius hp hX m)]]
  have hc₂ : conjugateEquiv ((adj[(X.iterateFrobenius hp hX n)]).comp adj[(X.iterateFrobenius hp hX m)]) adj[(X.iterateFrobenius hp hX m) ≫ (X.iterateFrobenius hp hX n)]
        (inverseImageComp R (X.iterateFrobenius hp hX n) (X.iterateFrobenius hp hX m)).inv =
      (directImageComp (ModuleCat.{u} R) (X.iterateFrobenius hp hX n) (X.iterateFrobenius hp hX m)).hom :=
    congrArg Iso.inv (Iso.ext (conjugate_inverseImageComp R (X.iterateFrobenius hp hX n) (X.iterateFrobenius hp hX m)) :
      conjugateIsoEquiv adj[(X.iterateFrobenius hp hX m) ≫ (X.iterateFrobenius hp hX n)] ((adj[(X.iterateFrobenius hp hX n)]).comp adj[(X.iterateFrobenius hp hX m)]) (inverseImageComp R (X.iterateFrobenius hp hX n) (X.iterateFrobenius hp hX m)) =
        (directImageComp (ModuleCat.{u} R) (X.iterateFrobenius hp hX n) (X.iterateFrobenius hp hX m)).symm)
  rw [conjugateEquiv_inverseImageFrobeniusIso_hom, conjugateEquiv_leftUnitor_hom,
    conjugateEquiv_whiskerRight, conjugateEquiv_inverseImageFrobeniusIso_hom, hc₂,
    conjugate_inverseImageCongr, conjugateEquiv_inverseImageFrobeniusIso_hom]
  apply NatTrans.ext
  funext G
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  simp only [NatTrans.comp_app, ObjectProperty.FullSubcategory.comp_hom, whiskerLeft_app,
    rightUnitor_inv_app, directImageIterateFrobeniusIso_inv_app_hom_app,
    directImageComp_hom_app_hom_app, directImageCongr_inv_app_hom_app]
  have e : (D[X.iterateFrobenius hp hX m].obj G).obj.map
      ((siteIterateFrobeniusIso hp hX n).inv.app (unop U)).op =
      G.obj.map ((etaleObjectPullback (X.iterateFrobenius hp hX m)).map
        ((siteIterateFrobeniusIso hp hX n).inv.app (unop U))).op := rfl
  rw [e]
  simp only [ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app, Category.id_comp,
    ← Functor.map_comp, ← op_comp, Category.assoc]
  rw [siteIterateFrobeniusIso_add_inv]

@[reassoc]
theorem inverseImageCongr_hom_trans {Y Z : Scheme.{u}} {f g h : Z ⟶ Y} (p : f = g) (q : g = h) :
    (inverseImageCongr R p).hom ≫ (inverseImageCongr R q).hom =
      (inverseImageCongr R (p.trans q)).hom := by
  subst p q
  simp [inverseImageCongr_refl]

/-- The absolute Frobenius identification depends on the exponent only through the iterate. -/
theorem inverseImageFrobeniusIso_hom_eq_of_eq {k k' : ℕ} (h : k = k') :
    (inverseImageFrobeniusIso hp hX k R).hom =
      (inverseImageCongr R (congrArg (X.iterateFrobenius hp hX) h)).hom ≫
        (inverseImageFrobeniusIso hp hX k' R).hom := by
  subst h
  simp [inverseImageCongr_refl]

/-- Pasting the coefficients `I[pr] ⋙ I[F] ⟶ I[pr]` obtained from commuting squares
`F ≫ pr = pr ≫ a` and identifications `I[a] ≅ 𝟭`: for `F₁ ≫ Fj` over `a ≫ b`, with the
identification for `a ≫ b` composed from those for `a` and `b`, the coefficient of `F₁ ≫ Fj` is
the coefficient of `Fj` pulled back along `F₁`, followed by the coefficient of `F₁`. -/
theorem inverseImageSquare_coefficient_comp {X₀ X : Scheme.{u}} (pr : X ⟶ X₀) (F₁ Fj : X ⟶ X)
    (a b c : X₀ ⟶ X₀) (h₁ : F₁ ≫ pr = pr ≫ a) (hj : Fj ≫ pr = pr ≫ b)
    (hs : (F₁ ≫ Fj) ≫ pr = pr ≫ c) (κa : I[a] ≅ 𝟭 (ModuleSheaf X₀ R))
    (κb : I[b] ≅ 𝟭 (ModuleSheaf X₀ R)) (κc : I[c] ≅ 𝟭 (ModuleSheaf X₀ R)) (hc : c = a ≫ b)
    (hκ : κc.hom = (inverseImageCongr R hc).hom ≫ (inverseImageComp R b a).inv ≫
      whiskerRight κb.hom I[a] ≫ I[a].leftUnitor.hom ≫ κa.hom) :
    (inverseImageSquare R pr c (F₁ ≫ Fj) pr hs).hom ≫ whiskerRight κc.hom I[pr] ≫
        (Functor.leftUnitor I[pr]).hom =
      whiskerLeft I[pr] (inverseImageComp R Fj F₁).inv ≫
        (Functor.associator I[pr] I[Fj] I[F₁]).inv ≫
        whiskerRight ((inverseImageSquare R pr b Fj pr hj).hom ≫ whiskerRight κb.hom I[pr] ≫
          (Functor.leftUnitor I[pr]).hom) I[F₁] ≫
        (inverseImageSquare R pr a F₁ pr h₁).hom ≫ whiskerRight κa.hom I[pr] ≫
        (Functor.leftUnitor I[pr]).hom := by
  subst hc
  rw [hκ, inverseImageCongr_refl]
  apply NatTrans.ext
  funext G
  have nat := (inverseImageSquare R pr a F₁ pr h₁).hom.naturality (κb.hom.app G)
  have pas := inverseImageSquare_comp R pr b Fj pr hj a F₁ pr h₁ hs G
  simp only [Functor.comp_map] at nat
  simp only [Functor.id_obj] at nat
  have pas' : I[F₁].map ((inverseImageSquare R pr b Fj pr hj).hom.app G) ≫
      (inverseImageSquare R pr a F₁ pr h₁).hom.app (I[b].obj G) =
      (inverseImageComp R Fj F₁).hom.app (I[pr].obj G) ≫
        (inverseImageSquare R pr (a ≫ b) (F₁ ≫ Fj) pr hs).hom.app G ≫
        I[pr].map ((inverseImageComp R b a).inv.app G) := by
    rw [← reassoc_of% pas, ← Functor.map_comp, Iso.hom_inv_id_app]
    dsimp only [Functor.comp_obj]
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  simp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, leftUnitor_hom_app,
    associator_inv_app, Iso.refl_hom, Functor.map_comp, Category.id_comp, Category.assoc]
  dsimp only [Functor.id_obj, Functor.comp_obj]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  rw [reassoc_of% nat, reassoc_of% pas', Iso.inv_hom_id_app_assoc]

end Langlands.Geometry.EtaleAbsoluteFrobenius

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open EtaleDerivedSections EtaleInverseImage
open Langlands.Shimura.Coefficients

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {𝒪 : Type u} [CommRing 𝒪]

local notation "I[" f "]" => inverseImage f 𝒪

/-- The Frobenius coefficients of composite lifts paste: for lifts `F₁` of the Frobenius and `Fj`
of its `j`-th power, the coefficient of `F₁ ≫ Fj` for the `(j + 1)`-st power is the coefficient
of `Fj` pulled back along `F₁`, followed by the coefficient of `F₁`. -/
theorem frobeniusCoefficient_comp {k : Type u} [Field k] [Finite k] {X₀ X : Scheme.{u}}
    (f₀ : X₀ ⟶ Spec (.of k)) (pr : X ⟶ X₀) (F₁ Fj : X ⟶ X) (j : ℕ)
    (h₁ : F₁ ≫ pr = pr ≫ End.asHom (End.of f₀.modelFrobenius ^ 1))
    (hj : Fj ≫ pr = pr ≫ End.asHom (End.of f₀.modelFrobenius ^ j))
    (hs : (F₁ ≫ Fj) ≫ pr = pr ≫ End.asHom (End.of f₀.modelFrobenius ^ (j + 1))) :
    frobeniusCoefficient (𝒪 := 𝒪) f₀ pr (F₁ ≫ Fj) (j + 1) hs =
      whiskerLeft I[pr] (inverseImageComp 𝒪 Fj F₁).inv ≫
        (Functor.associator I[pr] I[Fj] I[F₁]).inv ≫
        whiskerRight (frobeniusCoefficient (𝒪 := 𝒪) f₀ pr Fj j hj) I[F₁] ≫
        frobeniusCoefficient (𝒪 := 𝒪) f₀ pr F₁ 1 h₁ := by
  have hp := FiniteField.ringChar_prime k
  have hX : ((ringChar k : ℕ) : Γ(X₀, ⊤)) = 0 := Scheme.isOfCharacteristic_of_hom_spec f₀
  have e : FiniteField.frobeniusExponent k * (j + 1) =
      FiniteField.frobeniusExponent k * 1 + FiniteField.frobeniusExponent k * j := by ring
  have hc : X₀.iterateFrobenius (FiniteField.ringChar_prime k)
        (Scheme.isOfCharacteristic_of_hom_spec f₀) (FiniteField.frobeniusExponent k * (j + 1)) =
      X₀.iterateFrobenius (FiniteField.ringChar_prime k)
          (Scheme.isOfCharacteristic_of_hom_spec f₀) (FiniteField.frobeniusExponent k * 1) ≫
        X₀.iterateFrobenius (FiniteField.ringChar_prime k)
          (Scheme.isOfCharacteristic_of_hom_spec f₀) (FiniteField.frobeniusExponent k * j) :=
    (congrArg (X₀.iterateFrobenius (FiniteField.ringChar_prime k)
      (Scheme.isOfCharacteristic_of_hom_spec f₀)) e).trans
      (Scheme.iterateFrobenius_add _ X₀ _ _ _)
  unfold frobeniusCoefficient
  refine EtaleAbsoluteFrobenius.inverseImageSquare_coefficient_comp 𝒪 pr F₁ Fj _ _ _ _ _ _
    _ _ _ hc ?_
  rw [EtaleAbsoluteFrobenius.inverseImageFrobeniusIso_hom_eq_of_eq _ _ 𝒪 e,
    EtaleAbsoluteFrobenius.inverseImageFrobeniusIso_add_hom,
    EtaleAbsoluteFrobenius.inverseImageCongr_hom_trans_assoc]

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
