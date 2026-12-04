import Langlands.Correspondence.Laumon.ArithmeticKummerLisse
import Langlands.Correspondence.Laumon.ArithmeticKummerPullback
import Langlands.Correspondence.Laumon.GmPowerMaps

/-!
# Arithmetic Kummer lines under inversion

On the cover of a unit, inversion sends the tautological root to the
reciprocal root and conjugates the deck action by negation of the index.
The images of the two character projectors are isomorphic for any global
root of unity supplying the translations. Over a finite field with a
primitive root, this calculation gives the pullback of a Kummer line
along inversion of `𝔾_m`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ArtinSchreierTrace
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Reciprocal

variable (Y : Scheme.{u}) (n : ℕ) [NeZero n] (a : Γ(Y, ⊤)ˣ)

private theorem units_map_kummerCoverInv_root :
    Units.map (Scheme.kummerCoverInv Y n a).appTop.hom.toMonoidHom (Scheme.kummerRootUnit Y n a⁻¹) =
      (Scheme.kummerRootUnit Y n a)⁻¹ := by
  apply Units.ext
  exact (congrArg (Scheme.kummerCoverInv Y n a).appTop
    (Scheme.coe_kummerRootUnit Y n a⁻¹)).trans (Scheme.kummerCoverInv_appTop_root Y n a)

private theorem kummerCoverInv_involution :
    Scheme.kummerCoverInv Y n a ≫ Scheme.kummerCoverInv Y n a⁻¹ = 𝟙 (Y.kummerCover n (a : Γ(Y, ⊤))) := by
  apply Scheme.kummerCover_hom_ext
  · simp only [Category.assoc, Scheme.kummerCoverInv_comp_π, Category.id_comp]
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.kummerCoverInv_appTop_root Y n a⁻¹,
      Scheme.Hom.id_appTop, CommRingCat.id_apply]
    have h : Units.map (Scheme.kummerCoverInv Y n a).appTop.hom.toMonoidHom
        (Scheme.kummerRootUnit Y n a⁻¹)⁻¹ = Scheme.kummerRootUnit Y n a := by
      rw [map_inv, units_map_kummerCoverInv_root, inv_inv]
    exact (congrArg Units.val h).trans (Scheme.coe_kummerRootUnit Y n a)

/-- Inversion of the tautological root is an isomorphism of covers over the same base. -/
def kummerCoverInvIso :
    kummerCoverOver Y n (a : Γ(Y, ⊤)) ≅ kummerCoverOver Y n (↑a⁻¹ : Γ(Y, ⊤)) :=
  Over.isoMk
    { hom := Scheme.kummerCoverInv Y n a
      inv := Scheme.kummerCoverInv Y n a⁻¹
      hom_inv_id := kummerCoverInv_involution Y n a
      inv_hom_id := kummerCoverInv_involution Y n a⁻¹ }
    (Scheme.kummerCoverInv_comp_π Y n a)

private theorem kummerCoverInvIso_translation {ζ : Γ(Y, ⊤)} (hζ : ζ ^ n = 1) (c : ZMod n) :
    kummerCoverTranslation hζ c ≫ (kummerCoverInvIso Y n a).hom =
      (kummerCoverInvIso Y n a).hom ≫ kummerCoverTranslation hζ (-c) :=
  Over.OverMorphism.ext (Scheme.kummerCoverInv_vadd Y n a ζ hζ c)

end Reciprocal

section Projectors

variable {Y : Scheme.{u}} {n : ℕ} [NeZero n] {ζ : Γ(Y, ⊤)} (hζ : ζ ^ n = 1)
  (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

private theorem condensedKummerProjector_neg_indices (f : Γ(Y, ⊤))
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    condensedProjector Λ (ZMod n) (kummerCoverOver Y n f)
        (fun c ↦ kummerCoverTranslation hζ (-c)) (condensedKummerCharacter ℓ χ) =
      condensedKummerProjector (f := f) hζ ℓ χ⁻¹ := by
  classical
  unfold condensedKummerProjector condensedProjector
  refine Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ fun c ↦ ?_
  have hc : condensedKummerCharacter.{u} ℓ χ⁻¹ c = condensedKummerCharacter.{u} ℓ χ (-c) := rfl
  simp only [Equiv.neg_apply, neg_neg, hc]

/-- For `n > 0` and a global `ζ` satisfying `ζ ^ n = 1`, the character-projector
image of the reciprocal unit is isomorphic to the inverse-character projector
image of the unit over the same base. The images can vanish under these hypotheses. -/
def condensedKummerLine_reciprocalIso (a : Γ(Y, ⊤)ˣ) (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    condensedKummerLine (f := (↑a⁻¹ : Γ(Y, ⊤))) hζ ℓ χ ≅
      condensedKummerLine (f := (a : Γ(Y, ⊤))) hζ ℓ χ⁻¹ := by
  let e : kummerCoverOver Y n (↑a⁻¹ : Γ(Y, ⊤)) ≅ kummerCoverOver Y n (a : Γ(Y, ⊤)) :=
    kummerCoverInvIso Y n a⁻¹
  let E := condensedCoverIso Λ e
  have h := condensedProjector_conjugacy Λ (ZMod n) e (kummerCoverTranslation hζ)
    (fun c ↦ kummerCoverTranslation hζ (-c)) (kummerCoverInvIso_translation Y n a⁻¹ hζ)
    (condensedKummerCharacter ℓ χ)
  rw [condensedKummerProjector_neg_indices hζ ℓ (a : Γ(Y, ⊤)) χ] at h
  let A : Arrow.mk (condensedKummerProjector (f := (↑a⁻¹ : Γ(Y, ⊤))) hζ ℓ χ).asHom ≅
      Arrow.mk (condensedKummerProjector (f := (a : Γ(Y, ⊤))) hζ ℓ χ⁻¹).asHom :=
    Arrow.isoMk E E h.symm
  exact Limits.im.mapIso A

end Projectors

section PuncturedLine

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
  (n : ℕ) [NeZero n] {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)

local notation "U" => fourierPuncturedLine k
local notation "Λ" => Profinite.padicAlgClRingObj ℓ

private theorem condensedKummerLine_congr_of_sections {Y : Scheme.{u}} {f₁ f₂ ζ₁ ζ₂ : Γ(Y, ⊤)}
    (hf : f₁ = f₂) (hζ : ζ₁ = ζ₂) (h₁ : ζ₁ ^ n = 1) (h₂ : ζ₂ ^ n = 1)
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    condensedKummerLine (f := f₁) h₁ ℓ χ = condensedKummerLine (f := f₂) h₂ ℓ χ := by
  subst f₂ ζ₂
  rfl

private theorem nonempty_kummerLineInversionIso (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    Nonempty (L((gmZPow k (-1))^*⟦Λ⟧).obj
      ((DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ)) ≅
      (DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ⁻¹)) := by
  let g : U ⟶ U := Over.homMk (gmZPow k (-1)) (gmZPow_comp_gmStructure k (-1))
  let ζ := puncturedRootOfUnity k ζ₀
  let hζ := puncturedRootOfUnity_pow k n hζ₀
  let s : Spec (.of (AlgebraicClosure k)) ⟶ (U).left :=
    puncturedLineOne k (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))
  have hζg : g.left.appTop ζ = ζ := kummerConstantRoot_map g ζ₀
  have hζ' : g.left.appTop ζ ^ n = 1 := hζg.symm ▸ hζ
  obtain ⟨e⟩ := nonempty_iso_derivedUpperStar_condensedKummerLine hζ ℓ g.left
    (kummerExponent_isUnit_section U hζ₀) (gmCoordinate_isUnit k) hζ' s
    (kummerConstantRoot_isPrimitiveRoot U (s ≫ g.left) hζ₀) χ
  have hf : g.left.appTop (puncturedCoordinate k) = ((gmUnit k)⁻¹).val := by
    change (gmZPow k (-1)).appTop (gmCoordinate k) = _
    rw [gmZPow_appTop_gmCoordinate, zpow_neg_one]
  have hline := condensedKummerLine_congr_of_sections ℓ n hf hζg hζ' hζ χ
  rw [kummerLine_eq_condensedKummerLine k ℓ n hζ₀ χ,
    kummerLine_eq_condensedKummerLine k ℓ n hζ₀ χ⁻¹]
  exact ⟨e ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso
    (eqToIso hline ≪≫ condensedKummerLine_reciprocalIso hζ ℓ (gmUnit k) χ)⟩

/-- Over a finite field with a chosen primitive `n`-th root, arithmetic pullback
by `x ↦ x⁻¹` exchanges the degree-zero Kummer lines of a character and its inverse.
The construction also applies to the trivial character. -/
def kummerLineInversionIso (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    L((gmZPow k (-1))^*⟦Λ⟧).obj
      ((DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ)) ≅
      (DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ⁻¹) :=
  (nonempty_kummerLineInversionIso k ℓ n hζ₀ χ).some

end PuncturedLine

end Langlands.Henniart.Laumon
