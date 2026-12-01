import Langlands.Correspondence.Laumon.CondensedArtinSchreierStalk
import WeilConjectures.WeilObject.Sheaf.Stalk
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Coherence

/-!
# The Galois action on a stalk of a pulled-back Artin–Schreier sheaf

Let `h' : X' ⟶ 𝔸¹` and `M = h'^* L_ψ` the pullback of the condensed Artin–Schreier sheaf. At a
point `x : P ⟶ X'` fixed by an endomorphism `σ : P ⟶ P` (`σ ≫ x = x`), with a trivialization
`τ : σ^* ≅ 𝟭` of the pullback along `σ` that is normalized on the regular module (the inverse
of `τ` at `Λ_P` followed by the comparison `σ^* Λ_P ≅ Λ_P` of `condensedRegularPullbackIso` is
the identity), the Galois action on `x^* M` is `x^* M ⟶ σ^* x^* M ≅ (σ ≫ x)^* M = x^* M`.
Assume `|k|` is invertible in `Γ(Λ)`, so that the stalk chart `x^* M ≅ (x ≫ h')^* L_ψ ≅ Λ_P` of
a root is an isomorphism. If `w : P ⟶ 𝔸¹` is a root of `u^q − u = x ≫ h'` and `σ` moves it by
`c ∈ k` (`σ ≫ w = w ≫ τ_c`), then under the stalk chart of `w` the Galois action is the
multiplication by `ψ(−c)` (`condensedArtinSchreierGalois_comp_chart`). Without the
normalization of `τ` the formula fails: replacing `τ` by its composite with `−1` changes the
action by the sign `−1`.
-/

noncomputable section

set_option quotPrecheck false

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.ProEtale
open scoped CategoryTheory.Obj

attribute [-instance] InternalAbelianSheafModule.comparison_essentiallySmall

namespace Langlands.Henniart.Laumon

section Transport

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- Transport along an equality `x₁ = x₂` commutes with the composition isomorphisms
`(xᵢ ≫ h')^* ≅ h'^* ⋙ xᵢ^*`. -/
@[reassoc]
theorem upperStarEqToIso_hom_app_comp_upperStarComp_inv_app {P X Y : Scheme.{u}}
    {x₁ x₂ : P ⟶ X} (e : x₁ = x₂) (h' : X ⟶ Y)
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y)) :
    (CondensedRing.upperStarEqToIso Λ e).hom.app ((CondensedRing.upperStar Λ h').obj M) ≫
        (CondensedRing.upperStarComp Λ x₂ h').inv.app M =
      (CondensedRing.upperStarComp Λ x₁ h').inv.app M ≫
        (CondensedRing.upperStarEqToIso Λ (congrArg (· ≫ h') e)).hom.app M := by
  subst e
  simp [CondensedRing.upperStarEqToIso_hom_app]

/-- A transport along `a = b` followed by a transport along `b = c` is the transport along
`a = c`. -/
@[reassoc]
theorem upperStarCongr_hom_app_comp_upperStarEqToIso_hom_app {P Y : Scheme.{u}}
    {a b c : P ⟶ Y} (e₁ : a = b) (e₂ : b = c)
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y)) :
    (CondensedRing.upperStarCongr Λ e₁).hom.app M ≫
        (CondensedRing.upperStarEqToIso Λ e₂).hom.app M =
      (CondensedRing.upperStarEqToIso Λ (e₁.trans e₂)).hom.app M := by
  subst e₁ e₂
  simp [CondensedRing.upperStarCongr, CondensedRing.upperStarEqToIso_hom_app]

/-- The associativity of the composition isomorphisms of pullbacks, for their inverses. -/
@[reassoc]
theorem upperStarComp_inv_app_comp_upperStarComp_inv_app {P X Y Z : Scheme.{u}}
    (f : P ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z)
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1}) (condensedRingObj Λ Z)) :
    (CondensedRing.upperStarComp Λ f g).inv.app ((CondensedRing.upperStar Λ h).obj M) ≫
        (CondensedRing.upperStarComp Λ (f ≫ g) h).inv.app M =
      (CondensedRing.upperStar Λ f).map ((CondensedRing.upperStarComp Λ g h).inv.app M) ≫
        (CondensedRing.upperStarComp Λ f (g ≫ h)).inv.app M ≫
        (CondensedRing.upperStarCongr Λ (Category.assoc f g h).symm).hom.app M := by
  have := congrArg (fun e ↦ e.inv.app M) (CondensedRing.upperStarComp_assoc Λ f g h)
  simp only [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerRight_inv,
    Functor.whiskerRight_app, Functor.associator_inv_app, Functor.isoWhiskerLeft_inv,
    Functor.whiskerLeft_app, Category.id_comp, Category.assoc] at this
  rw [reassoc_of% this, Iso.inv_hom_id_app, Category.comp_id]

end Transport

section ArtinSchreier

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (k : Type u) [Field k] [Fintype k]

set_option hygiene false in
local notation "𝔸" => AffineSpace PUnit.{u + 1} (Spec (CommRingCat.of k))
set_option hygiene false in
local notation "q" =>
  AffineSpace.artinSchreierMap PUnit.{u + 1} (Spec (CommRingCat.of k)) (Fintype.card k)

/-- Transporting the stalk chart along an equality of points `y₁ = y₂`. -/
@[reassoc]
theorem upperStarEqToIso_hom_app_comp_condensedArtinSchreierStalkChart
    (ψ : AddChar k (MonObj.Γ Λ)) {P : Scheme.{u}} {y₁ y₂ : P ⟶ 𝔸} (e : y₁ = y₂) (w : P ⟶ 𝔸)
    (hw : w ≫ q = y₂) :
    (CondensedRing.upperStarEqToIso Λ e).hom.app (condensedArtinSchreierSheaf Λ k ψ) ≫
        condensedArtinSchreierStalkChart Λ k ψ y₂ w hw =
      condensedArtinSchreierStalkChart Λ k ψ y₁ w (hw.trans e.symm) := by
  subst e
  simp [CondensedRing.upperStarEqToIso_hom_app]

/-- The stalk chart of `M = h'^* L_ψ` at `x : P ⟶ X'` given by a root `w` of
`u^q − u = x ≫ h'`: the composition isomorphism `x^* h'^* L_ψ ≅ (x ≫ h')^* L_ψ` followed by
the stalk chart of `L_ψ` at `x ≫ h'`. -/
def condensedArtinSchreierPullbackChart (ψ : AddChar k (MonObj.Γ Λ)) {P X' : Scheme.{u}}
    (x : P ⟶ X') (h' : X' ⟶ 𝔸) (w : P ⟶ 𝔸) (hw : w ≫ q = x ≫ h') :
    (CondensedRing.upperStar Λ x).obj
        ((CondensedRing.upperStar Λ h').obj (condensedArtinSchreierSheaf Λ k ψ)) ⟶
      Mod.regular (condensedRingObj Λ P) :=
  (CondensedRing.upperStarComp Λ x h').inv.app (condensedArtinSchreierSheaf Λ k ψ) ≫
    condensedArtinSchreierStalkChart Λ k ψ (x ≫ h') w hw

variable [Invertible (Fintype.card k : MonObj.Γ Λ)]

instance isIso_condensedArtinSchreierPullbackChart (ψ : AddChar k (MonObj.Γ Λ))
    {P X' : Scheme.{u}} (x : P ⟶ X') (h' : X' ⟶ 𝔸) (w : P ⟶ 𝔸) (hw : w ≫ q = x ≫ h') :
    IsIso (condensedArtinSchreierPullbackChart Λ k ψ x h' w hw) := by
  unfold condensedArtinSchreierPullbackChart
  infer_instance

/-- **The Galois action on a stalk of `h'^* L_ψ`.** Let `σ : P ⟶ P` fix the point
`x : P ⟶ X'`, let `τ : σ^* ≅ 𝟭` be compatible with the unit comparison of `σ^*` on the
regular module, and let `w` be a root of `u^q − u = x ≫ h'` that `σ` moves by `c`:
`σ ≫ w = w ≫ τ_c`. Then the Galois action `x^* M ⟶ σ^* x^* M ≅ (σ ≫ x)^* M = x^* M` on
`M = h'^* L_ψ`, followed by the stalk chart of `w`, is `ψ(−c)` times the stalk chart. -/
theorem condensedArtinSchreierGalois_comp_chart (ψ : AddChar k (MonObj.Γ Λ))
    {P X' : Scheme.{u}} (σ : P ⟶ P) (x : P ⟶ X') (h : σ ≫ x = x) (h' : X' ⟶ 𝔸)
    (w : P ⟶ 𝔸) (hw : w ≫ q = x ≫ h') (c : k)
    (hc : σ ≫ w = w ≫ Etale.artinSchreierTranslation k c)
    (τ : CondensedRing.upperStar Λ σ ≅ 𝟭 _)
    (hτ : τ.inv.app (Mod.regular (condensedRingObj Λ P)) ≫
      (condensedRegularPullbackIso Λ σ).hom = 𝟙 _) :
    let := Mod.linearOfRingHom (MonObj.Γ.mapFunctor (upperStarFromPoint P) (R := Λ))
    (τ.inv.app ((CondensedRing.upperStar Λ x).obj
          ((CondensedRing.upperStar Λ h').obj (condensedArtinSchreierSheaf Λ k ψ))) ≫
        (CondensedRing.upperStarComp Λ σ x).inv.app
          ((CondensedRing.upperStar Λ h').obj (condensedArtinSchreierSheaf Λ k ψ)) ≫
        (CondensedRing.upperStarEqToIso Λ h).hom.app
          ((CondensedRing.upperStar Λ h').obj (condensedArtinSchreierSheaf Λ k ψ))) ≫
      condensedArtinSchreierPullbackChart Λ k ψ x h' w hw =
    ψ (-c) • condensedArtinSchreierPullbackChart Λ k ψ x h' w hw := by
  let := Mod.linearOfRingHom (MonObj.Γ.mapFunctor (upperStarFromPoint P) (R := Λ))
  set L := condensedArtinSchreierSheaf Λ k ψ
  have hy : σ ≫ x ≫ h' = x ≫ h' := by rw [← Category.assoc, h]
  -- the root `w` of `u^q − u = σ ≫ x ≫ h'` is the translate of the root `σ ≫ w` by `-c`
  have hw' : (σ ≫ w) ≫ q = σ ≫ x ≫ h' := by rw [Category.assoc, hw]
  have hroot : (σ ≫ w) ≫ Etale.artinSchreierTranslation k (-c) = w := by
    rw [hc, Category.assoc, ← Etale.artinSchreierTranslation_add, add_neg_cancel,
      Etale.artinSchreierTranslation_zero, Category.comp_id]
  have hchart : condensedArtinSchreierStalkChart Λ k ψ (σ ≫ x ≫ h') w (hw.trans hy.symm) =
      ψ (-c) • ((CondensedRing.upperStarComp Λ σ (x ≫ h')).hom.app L ≫
        (CondensedRing.upperStar Λ σ).map
          (condensedArtinSchreierStalkChart Λ k ψ (x ≫ h') w hw) ≫
        (condensedRegularPullbackIso Λ σ).hom) := by
    rw [condensedArtinSchreierStalkChart_congr Λ k ψ (σ ≫ x ≫ h') hroot.symm _
      (by rw [Category.assoc, Etale.artinSchreierTranslation_comp_artinSchreierMap, hw']),
      condensedArtinSchreierStalkChart_translation Λ k ψ (σ ≫ x ≫ h') (σ ≫ w) hw' (-c)]
    congr 1
    exact condensedArtinSchreierStalkChart_comp_left Λ k ψ σ (x ≫ h') w hw
  have hn := τ.inv.naturality (condensedArtinSchreierPullbackChart Λ k ψ x h' w hw)
  simp only [Functor.id_obj, Functor.id_map] at hn
  unfold condensedArtinSchreierPullbackChart at hn ⊢
  simp only [Category.assoc]
  rw [upperStarEqToIso_hom_app_comp_upperStarComp_inv_app_assoc,
    upperStarComp_inv_app_comp_upperStarComp_inv_app_assoc,
    upperStarCongr_hom_app_comp_upperStarEqToIso_hom_app_assoc,
    upperStarEqToIso_hom_app_comp_condensedArtinSchreierStalkChart, hchart,
    Linear.comp_smul, Linear.comp_smul, Linear.comp_smul, Iso.inv_hom_id_app_assoc,
    ← Functor.map_comp_assoc, ← reassoc_of% hn, hτ]
  simp only [Functor.id_obj, Category.comp_id]

end ArtinSchreier

end Langlands.Henniart.Laumon
