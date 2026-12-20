import Langlands.AlgebraicGeometry.NormalizationKernel.Conductor
import Langlands.AlgebraicGeometry.NormalizationKernel

/-! # A conductor comparison on an affine open -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite

namespace Langlands.AlgebraicGeometry.NormalizationKernel

variable {Y Z : Scheme.{u}} {ξ : Z ⟶ Y} {V W U : Y.Opens} {A B : Type u}
  [CommRing A] [CommRing B]

/-- Data on an affine open containing the non-isomorphism locus. -/
structure Patch (ξ : Z ⟶ Y) (V : Y.Opens) (i : A →+* B) (β : Γ(Z, ξ ⁻¹ᵁ V) →+* B) : Prop where
  affineHom : IsAffineHom ξ
  inj : ∀ W, Function.Injective (ξ.app W)
  affine : IsAffineOpen V
  outside : ∀ y : Y, y ∉ V → ∃ U : Y.Opens, y ∈ U ∧ IsIso (ξ ∣_ U)
  red : Reduces (ξ.app V).hom i β

/-- Restrict a function to a smaller open. -/
abbrev cut {X : Scheme.{u}} {P R : X.Opens} (h : R ≤ P) :=
  (X.presheaf.map (homOfLE h).op).hom

lemma cut_cut {X : Scheme.{u}} {P R S : X.Opens} (h : R ≤ P) (k : S ≤ R) (d : Γ(X,P)) :
    cut k (cut h d) = cut (k.trans h) d := by
  change X.presheaf.map _ (X.presheaf.map _ d) = _
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

lemma cut_app (ξ : Z ⟶ Y) (h : W ≤ V) (c : Γ(Y,V)) :
    cut (ξ.preimage_mono h) (ξ.app V c) = ξ.app W (cut h c) :=
  (ConcreteCategory.congr_hom (ξ.naturality (homOfLE h).op) c).symm

lemma app_iso_of_le (ξ : Z ⟶ Y) (h : W ≤ U) (hi : IsIso (ξ ∣_ U)) : IsIso (ξ.app W) := by
  have he : U.ι ''ᵁ (U.ι ⁻¹ᵁ W) = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr h
  have H : IsIso ((ξ ∣_ U).app (U.ι ⁻¹ᵁ W)) := inferInstance
  rw [morphismRestrict_app] at H
  have H' : IsIso (ξ.app (U.ι ''ᵁ (U.ι ⁻¹ᵁ W)) ≫
      Z.presheaf.map (eqToHom (image_morphismRestrict_preimage ξ U (U.ι ⁻¹ᵁ W))).op) := H
  rw [isIso_comp_right_iff] at H'
  rwa [he] at H'

namespace Patch
variable {i : A →+* B} {β : Γ(Z, ξ ⁻¹ᵁ V) →+* B} (P : Patch ξ V i β)
include P

lemma above : IsAffineOpen (ξ ⁻¹ᵁ V) := by
  have := P.affineHom
  exact P.affine.preimage ξ

lemma iso_of_zero (c : Γ(Y,V)) (hc : β (ξ.app V c) = 0) : IsIso (ξ ∣_ Y.basicOpen c) := by
  have := P.affineHom
  apply (isIso_morphismRestrict_iff_isIso_app ξ (P.affine.basicOpen c)).mpr
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨P.inj _, ?_⟩
  have := P.affine.isLocalization_basicOpen c
  have := P.above.isLocalization_basicOpen (ξ.app V c)
  rw [IsAffineOpen.app_basicOpen_eq_away_map ξ P.affine P.above c]
  refine (ConcreteCategory.bijective_of_isIso (Z.presheaf.map _)).2.comp ?_
  apply (IsLocalization.Away.map_surjective_iff _ _ (ξ.app V).hom c).mpr
  intro d
  obtain ⟨a, ha⟩ := (P.red.detect (ξ.app V c * d)).mp
    ⟨0, by rw [map_zero, map_mul, hc, zero_mul]⟩
  exact ⟨a, 1, by rw [pow_one]; exact ha⟩

lemma basic_unit (c : Γ(Y,V)) : IsUnit (cut (Y.basicOpen_le c) c) := by
  have := P.affine.isLocalization_basicOpen c
  exact IsLocalization.Away.algebraMap_isUnit c

lemma eq_of_cut {c : Γ(Y,V)} (hc : β (ξ.app V c) = 1) {d e : Γ(Z, ξ ⁻¹ᵁ V)}
    (h : cut (ξ.preimage_mono (Y.basicOpen_le c)) d = cut (ξ.preimage_mono (Y.basicOpen_le c)) e) :
    β d = β e := by
  let := (cut (ξ.preimage_mono (Y.basicOpen_le c))).toAlgebra
  have := P.above.isLocalization_of_eq_basicOpen (ξ.app V c)
    (homOfLE (ξ.preimage_mono (Y.basicOpen_le c))) (ξ.preimage_basicOpen c)
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (ξ.app V c) (S := Γ(Z, ξ ⁻¹ᵁ Y.basicOpen c))
    (a := d) (b := e) h
  simpa only [map_mul, map_pow, hc, one_pow, one_mul] using congrArg β hn

/-- If the restriction to a principal open containing the conductor descends,
its residue comes from the lower conductor ring. -/
lemma descend {c : Γ(Y,V)} (hc : β (ξ.app V c) = 1) {d : Γ(Z, ξ ⁻¹ᵁ V)}
    (a : Γ(Y, Y.basicOpen c))
    (ha : ξ.app _ a = cut (ξ.preimage_mono (Y.basicOpen_le c)) d) :
    ∃ b, i b = β d := by
  have := P.affine.isLocalization_basicOpen c
  obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj c a
  change a * cut (Y.basicOpen_le c) c ^ n = cut (Y.basicOpen_le c) x at hx
  have he : β (ξ.app V x) = β (d * ξ.app V c ^ n) := by
    apply P.eq_of_cut hc
    rw [map_mul, map_pow, cut_app ξ (Y.basicOpen_le c), ← hx, map_mul, map_pow, ha, cut_app ξ (Y.basicOpen_le c)]
  rw [map_mul, map_pow, hc, one_pow, mul_one] at he
  rw [← he]
  exact (P.red.detect _).mpr ⟨_, rfl⟩

end Patch
end Langlands.AlgebraicGeometry.NormalizationKernel
