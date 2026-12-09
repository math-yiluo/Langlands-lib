import Batteries.Tactic.OpenPrivate
import Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
import Langlands.Geometry.EtaleAbsoluteFrobeniusNaturality
import Langlands.Geometry.EtaleCoefficientDiagramPullback
import Langlands.Geometry.EtaleFrobeniusLocalBaseChange

/-! # Base change of Frobenius structures on geometric coefficient systems -/

noncomputable section

universe u

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open private modelFrobeniusPower_eq_iterate from Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory Opposite
open EtaleDerivedSections EtaleInverseImage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {R : Type u} [CommRing R]

local notation "I[" f "]" => inverseImage f R
local notation "Sq[" f "," i "," j "," g "," h "]" => inverseImageSquare R f i j g h

private theorem squareInverseImageMap_eq {A B C D : Scheme.{u}}
    (f : B ⟶ A) (i : C ⟶ A) (j : D ⟶ B) (g : D ⟶ C) (h : g ≫ i = j ≫ f)
    (L : ModuleSheaf A R) :
    squareInverseImageMap R f g i j h L = (Sq[f, i, j, g, h.symm]).hom.app L := by
  simp only [squareInverseImageMap, inverseImageSquare, projectionInverseImageIso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, NatTrans.comp_app, Category.assoc,
    inverseImageCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp,
    inverseImageCongr_inv_app]

/-- Inverse-image comparisons for the two paths around a commuting cube agree. -/
theorem inverseImageSquare_cube
    {X₀ X₁ Y₀ Y₁ X C Y D : Scheme.{u}}
    {pr : X ⟶ X₀} {qr : C ⟶ X₁} {pr' : Y ⟶ Y₀} {qr' : D ⟶ Y₁}
    {p₀ : Y₀ ⟶ X₀} {q₀ : Y₁ ⟶ X₁} {p : Y ⟶ X} {q : D ⟶ C}
    {f₀ : X₁ ⟶ X₀} {f₀' : Y₁ ⟶ Y₀} {f : C ⟶ X} {f' : D ⟶ Y}
    (hp : p ≫ pr = pr' ≫ p₀) (hq : q ≫ qr = qr' ≫ q₀)
    (h₀ : f₀' ≫ p₀ = q₀ ≫ f₀) (h₁ : f ≫ pr = qr ≫ f₀)
    (h₂ : f' ≫ pr' = qr' ≫ f₀') (h : f' ≫ p = q ≫ f) (L : ModuleSheaf X₀ R) :
    I[f'].map ((Sq[pr, p₀, p, pr', hp]).hom.app L) ≫
        (Sq[pr', f₀', f', qr', h₂]).hom.app (I[p₀].obj L) ≫
        I[qr'].map ((Sq[p₀, f₀, f₀', q₀, h₀]).hom.app L) =
      (Sq[p, f, f', q, h]).hom.app (I[pr].obj L) ≫
        I[q].map ((Sq[pr, f₀, f, qr, h₁]).hom.app L) ≫
        (Sq[qr, q₀, q, qr', hq]).hom.app (I[f₀].obj L) := by
  have hc : qr' ≫ q₀ ≫ f₀ = (q ≫ f) ≫ pr := by
    rw [← Category.assoc, ← hq, Category.assoc, ← h₁, Category.assoc]
  have hl := squareInverseImageMap_comp R pr pr' qr' p₀ f₀' (q₀ ≫ f₀) p f' (q ≫ f)
    hp.symm h₂.symm hc h₀ h L
  have hr := squareInverseImageMap_comp R pr qr qr' f₀ q₀ (q₀ ≫ f₀) f q (q ≫ f)
    h₁.symm hq.symm hc rfl rfl L
  simp only [squareInverseImageMap_eq] at hl hr
  let e := inverseImageComp R f₀ q₀
  apply (cancel_mono (I[qr'].map (e.hom.app L))).mp
  have hleft : (Sq[p₀, f₀, f₀', q₀, h₀]).hom.app L ≫ e.hom.app L =
      (projectionInverseImageIso R p₀ (q₀ ≫ f₀) f₀' h₀).hom.app L := by
    simp only [e, inverseImageSquare, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  have hright : (Sq[p, f, f', q, h]).hom.app (I[pr].obj L) ≫
      (projectionInverseImageIso R f (q ≫ f) q rfl).hom.app (I[pr].obj L) =
      (projectionInverseImageIso R p (q ≫ f) f' h).hom.app (I[pr].obj L) := by
    simp only [inverseImageSquare, projectionInverseImageIso, Iso.trans_hom, Iso.symm_hom,
      NatTrans.comp_app, inverseImageCongr_refl, Iso.refl_hom,
      Category.assoc, Category.comp_id, Iso.inv_hom_id_app]
  have he : (projectionInverseImageIso R f₀ (q₀ ≫ f₀) q₀ rfl).hom.app L = e.hom.app L := by
    simp [e, projectionInverseImageIso]
  rw [he] at hr
  simp only [Category.assoc, ← Functor.map_comp, hleft, ← hl, ← hright]
  exact congrArg ((Sq[p, f, f', q, h]).hom.app (I[pr].obj L) ≫ ·) hr

/-- The two equivalent pullbacks of the same coefficient system along a
commuting square of projections. -/
def projectionCoefficientSquareIso {X₀ Y₀ X Y : Scheme.{u}}
    {pr : X ⟶ X₀} {pr' : Y ⟶ Y₀} {p₀ : Y₀ ⟶ X₀} {p : Y ⟶ X}
    (L : ℕᵒᵖ ⥤ ModuleSheaf X₀ R) (hp : p ≫ pr = pr' ≫ p₀) :
    (L ⋙ I[pr]) ⋙ I[p] ≅ (L ⋙ I[p₀]) ⋙ I[pr'] :=
  Functor.associator L I[pr] I[p] ≪≫
    Functor.isoWhiskerLeft L (Sq[pr, p₀, p, pr', hp]) ≪≫
    (Functor.associator L I[p₀] I[pr']).symm

@[simp]
theorem projectionCoefficientSquareIso_hom_app {X₀ Y₀ X Y : Scheme.{u}}
    {pr : X ⟶ X₀} {pr' : Y ⟶ Y₀} {p₀ : Y₀ ⟶ X₀} {p : Y ⟶ X}
    (L : ℕᵒᵖ ⥤ ModuleSheaf X₀ R) (hp : p ≫ pr = pr' ≫ p₀) (m : ℕᵒᵖ) :
    (projectionCoefficientSquareIso L hp).hom.app m = (Sq[pr, p₀, p, pr', hp]).hom.app (L.obj m) := by
  simp only [projectionCoefficientSquareIso, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    Iso.symm_hom, NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskerLeft_app, Category.id_comp, Category.comp_id]

private theorem iterateCoefficient_baseChange_app {X₀ Y₀ X Y : Scheme.{u}}
    {pr : X ⟶ X₀} {pr' : Y ⟶ Y₀} {p₀ : Y₀ ⟶ X₀} {p : Y ⟶ X}
    {F : X ⟶ X} {F' : Y ⟶ Y} {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hX : X₀.IsOfCharacteristic ℓ) (hY : Y₀.IsOfCharacteristic ℓ) (n : ℕ)
    (hp : p ≫ pr = pr' ≫ p₀) (hf : F' ≫ p = p ≫ F)
    (hF : F ≫ pr = pr ≫ X₀.iterateFrobenius hℓ hX n)
    (hF' : F' ≫ pr' = pr' ≫ Y₀.iterateFrobenius hℓ hY n) (L : ModuleSheaf X₀ R) :
    I[F'].map ((Sq[pr, p₀, p, pr', hp]).hom.app L) ≫
        (Sq[pr', Y₀.iterateFrobenius hℓ hY n, F', pr', hF']).hom.app (I[p₀].obj L) ≫
        I[pr'].map ((EtaleAbsoluteFrobenius.inverseImageFrobeniusIso hℓ hY n R).hom.app
          (I[p₀].obj L)) =
      (Sq[p, F, F', p, hf]).hom.app (I[pr].obj L) ≫
        I[p].map ((Sq[pr, X₀.iterateFrobenius hℓ hX n, F, pr, hF]).hom.app L ≫
          I[pr].map ((EtaleAbsoluteFrobenius.inverseImageFrobeniusIso hℓ hX n R).hom.app L)) ≫
        (Sq[pr, p₀, p, pr', hp]).hom.app L := by
  have hn := EtaleAbsoluteFrobenius.inverseImageFrobeniusIso_naturality hℓ hX hY n p₀ R L
  rw [← hn, Functor.map_comp, ← Category.assoc _ _ (I[pr'].map _),
    ← Category.assoc _ _ (I[pr'].map _)]
  rw [inverseImageSquare_cube hp hp (Scheme.comp_iterateFrobenius hℓ p₀ hX hY n).symm hF hF' hf L]
  simp only [Category.assoc, Functor.map_comp]
  have hnat := (Sq[pr, p₀, p, pr', hp]).hom.naturality
    ((EtaleAbsoluteFrobenius.inverseImageFrobeniusIso hℓ hX n R).hom.app L)
  simp only [Functor.comp_map, Functor.id_obj] at hnat
  exact congrArg (fun t => (Sq[p, F, F', p, hf]).hom.app (I[pr].obj L) ≫
    I[p].map ((Sq[pr, X₀.iterateFrobenius hℓ hX n, F, pr, hF]).hom.app L) ≫ t) hnat.symm

private def iterateProjectionCoefficient {X₀ X : Scheme.{u}}
    {pr : X ⟶ X₀} {F : X ⟶ X} {ℓ : ℕ} (hℓ : ℓ.Prime) (hX : X₀.IsOfCharacteristic ℓ)
    (n : ℕ) (hF : F ≫ pr = pr ≫ X₀.iterateFrobenius hℓ hX n) :
    I[pr] ⋙ I[F] ⟶ I[pr] :=
  (Sq[pr, X₀.iterateFrobenius hℓ hX n, F, pr, hF]).hom ≫
    Functor.whiskerRight (EtaleAbsoluteFrobenius.inverseImageFrobeniusIso hℓ hX n R).hom I[pr] ≫
    (Functor.leftUnitor I[pr]).hom

private theorem iterateProjectionCoefficient_baseChange {X₀ Y₀ X Y : Scheme.{u}}
    {pr : X ⟶ X₀} {pr' : Y ⟶ Y₀} {p₀ : Y₀ ⟶ X₀} {p : Y ⟶ X}
    {F : X ⟶ X} {F' : Y ⟶ Y} {ℓ ℓ' : ℕ} (hℓ : ℓ.Prime) (hℓ' : ℓ'.Prime)
    (hX : X₀.IsOfCharacteristic ℓ) (hY : Y₀.IsOfCharacteristic ℓ') (n n' : ℕ)
    (hchar : ℓ = ℓ') (hn : n = n')
    (hp : p ≫ pr = pr' ≫ p₀) (hf : F' ≫ p = p ≫ F)
    (hF : F ≫ pr = pr ≫ X₀.iterateFrobenius hℓ hX n)
    (hF' : F' ≫ pr' = pr' ≫ Y₀.iterateFrobenius hℓ' hY n') (L : ℕᵒᵖ ⥤ ModuleSheaf X₀ R) :
    Functor.whiskerRight (projectionCoefficientSquareIso L hp).hom I[F'] ≫
        ((Functor.associator (L ⋙ I[p₀]) I[pr'] I[F']).hom ≫
          Functor.whiskerLeft (L ⋙ I[p₀]) (iterateProjectionCoefficient (R := R) hℓ' hY n' hF')) =
      frobeniusCoefficientPullback hf ((Functor.associator L I[pr] I[F]).hom ≫ Functor.whiskerLeft L
        (iterateProjectionCoefficient (R := R) hℓ hX n hF)) ≫
        (projectionCoefficientSquareIso L hp).hom := by
  subst ℓ' n'
  refine NatTrans.ext (funext fun m => ?_)
  simpa only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    projectionCoefficientSquareIso_hom_app, iterateProjectionCoefficient, Functor.leftUnitor_hom_app,
    frobeniusCoefficientPullback, Functor.comp_obj, Functor.id_obj, Functor.associator_hom_app,
    Category.id_comp, Category.comp_id, Category.assoc] using
    iterateCoefficient_baseChange_app (R := R) hℓ hX hY n hp hf hF hF' (L.obj m)

/-- Over finite fields of equal characteristic and cardinality, the Frobenius
structure on model coefficients commutes with the projection comparison. -/
theorem frobeniusCoefficient_baseChange {k k' : Type u} [Field k] [Field k'] [Finite k] [Finite k']
    {X₀ Y₀ X Y : Scheme.{u}} (f₀ : X₀ ⟶ Spec (.of k)) (f₀' : Y₀ ⟶ Spec (.of k'))
    (hchar : ringChar k = ringChar k') (hcard : Nat.card k = Nat.card k')
    {pr : X ⟶ X₀} {pr' : Y ⟶ Y₀} {p₀ : Y₀ ⟶ X₀} {p : Y ⟶ X}
    {F : X ⟶ X} {F' : Y ⟶ Y} (j : ℕ)
    (hp : p ≫ pr = pr' ≫ p₀) (hf : F' ≫ p = p ≫ F)
    (hF : F ≫ pr = pr ≫ End.asHom (End.of f₀.modelFrobenius ^ j))
    (hF' : F' ≫ pr' = pr' ≫ End.asHom (End.of f₀'.modelFrobenius ^ j))
    (L : ℕᵒᵖ ⥤ ModuleSheaf X₀ R) :
    Functor.whiskerRight (projectionCoefficientSquareIso L hp).hom I[F'] ≫
        ((Functor.associator (L ⋙ I[p₀]) I[pr'] I[F']).hom ≫
          Functor.whiskerLeft (L ⋙ I[p₀]) (frobeniusCoefficient (𝒪 := R) f₀' pr' F' j hF')) =
      frobeniusCoefficientPullback hf ((Functor.associator L I[pr] I[F]).hom ≫
        Functor.whiskerLeft L (frobeniusCoefficient (𝒪 := R) f₀ pr F j hF)) ≫
        (projectionCoefficientSquareIso L hp).hom := by
  have hn : FiniteField.frobeniusExponent k * j = FiniteField.frobeniusExponent k' * j := by
    unfold FiniteField.frobeniusExponent
    rw [hcard, hchar]
  exact iterateProjectionCoefficient_baseChange
    (FiniteField.ringChar_prime k) (FiniteField.ringChar_prime k')
    (Scheme.isOfCharacteristic_of_hom_spec f₀) (Scheme.isOfCharacteristic_of_hom_spec f₀')
    _ _ hchar hn hp hf
    (hF.trans (congrArg (pr ≫ ·) (modelFrobeniusPower_eq_iterate f₀ j)))
    (hF'.trans (congrArg (pr' ≫ ·) (modelFrobeniusPower_eq_iterate f₀' j))) L

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
