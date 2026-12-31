import Langlands.Ngo.Hitchin.BunDiagonal.UniformBound
import Langlands.Ngo.Hitchin.BunDiagonal.Overlap
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! # Coordinates on affine charts of a product over the field -/

noncomputable section
universe u
open TensorProduct CategoryTheory AlgebraicGeometry Opposite

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Langlands.Ngo.Hitchin.BunDiagonal

variable {k C D : Type u} [Field k] [CommRing C] [Algebra k C] [CommRing D] [Algebra k D]
  {X : Over (Spec (.of k))}

section
variable {Y Z W : Scheme.{u}} {f : Y ⟶ X.left} {g : Z ⟶ X.left} {l : W ⟶ X.left}
  {u : Z ⟶ Y} {v : W ⟶ Z}

lemma pre_le (e : u ≫ f = g) (U : X.left.Opens) : g ⁻¹ᵁ U ≤ u ⁻¹ᵁ f ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, e]

abbrev onChart (e : u ≫ f = g) (U : X.left.Opens) : SectionsOver f U →+* SectionsOver g U :=
  (u.appLE _ _ (pre_le e U)).hom

lemma onChart_comp (e : u ≫ f = g) (e' : v ≫ g = l) (U : X.left.Opens) (b : SectionsOver f U) :
    onChart e' U (onChart e U b) =
      onChart (show (v ≫ u) ≫ f = l by rw [Category.assoc, e, e']) U b := by
  change (u.appLE _ _ (pre_le e U) ≫ v.appLE _ _ (pre_le e' U)) b = _
  rw [Scheme.Hom.appLE_comp_appLE]

lemma onChart_res (e : u ≫ f = g) {U V : X.left.Opens} (h : V ≤ U) (b : SectionsOver f U) :
    locRes g h (onChart e U b) = onChart e V (locRes f h b) := by
  change (u.appLE _ _ (pre_le e U) ≫ Z.presheaf.map (homOfLE (g.preimage_mono h)).op) b =
    (Y.presheaf.map (homOfLE (f.preimage_mono h)).op ≫ u.appLE _ _ (pre_le e V)) b
  rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]

lemma onChart_app (e : u ≫ f = g) (U : X.left.Opens) (a : Coord X U) :
    onChart e U (f.app U a) = g.app U a := by
  subst g
  change (f.app U ≫ u.appLE _ _ (pre_le (g := u ≫ f) (u := u) (f := f) rfl U)) a = _
  rw [← Scheme.Hom.comp_appLE, Scheme.Hom.appLE_eq_app]

end

/-- An affine parameter scheme with specified coordinates and a product square. -/
structure Grid (X : Over (Spec (.of k))) (C : Type u) [CommRing C] [Algebra k C] where
  S : Scheme.{u}
  Z : Scheme.{u}
  [affine : IsAffine S]
  s : S ⟶ Spec (.of k)
  f : Z ⟶ S
  g : Z ⟶ X.left
  pb : IsPullback f g s X.hom
  e : CommRingCat.of C ≅ Γ(S, ⊤)
  compat : CommRingCat.ofHom (algebraMap k C) ≫ e.hom = (Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop

attribute [instance] Grid.affine

namespace Grid
variable (G : Grid X C) {U V : X.left.Opens}

instance : IsAffineHom G.g :=
  isAffineHom_isStableUnderBaseChange.of_isPullback G.pb inferInstance

abbrev first (U : X.left.Opens) : CommRingCat.of C ⟶ SectionsOver G.g U :=
  G.e.hom ≫ G.f.appLE ⊤ (G.g ⁻¹ᵁ U) le_top

lemma square (hu : IsAffineOpen U) :
    IsPushout (CommRingCat.ofHom (algebraMap k C))
      (CommRingCat.ofHom (algebraMap k (Coord X U))) (G.first U) (G.g.app U) := by
  have eq : G.g ⁻¹ᵁ U = G.f ⁻¹ᵁ ⊤ ⊓ G.g ⁻¹ᵁ U := by simp
  have h := (isIso_pushoutSection_iff G.pb (US := ⊤) (UT := U) (UX := ⊤)
    le_top le_top eq).mp (isIso_pushoutSection_of_isAffineOpen G.pb _ _ eq
      (isAffineOpen_top _) hu (isAffineOpen_top _))
  refine h.of_iso' (Scheme.ΓSpecIso (.of k)).symm G.e (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simpa [Scheme.Hom.appLE] using G.compat.symm
  · simp only [Iso.refl_hom, Category.comp_id]
    rfl
  · simp [first]
  · simp [Scheme.Hom.appLE_eq_app]

/-- Functions on the product chart are tensors of functions on its factors. -/
def iso (hu : IsAffineOpen U) : CommRingCat.of (C ⊗[k] Coord X U) ≅ SectionsOver G.g U :=
  (CommRingCat.isPushout_tensorProduct k C (Coord X U)).isoIsPushout _ _ (G.square hu)

abbrev equiv (hu : IsAffineOpen U) : C ⊗[k] Coord X U ≃+* SectionsOver G.g U :=
  (G.iso hu).commRingCatIsoToRingEquiv

lemma equiv_left (hu : IsAffineOpen U) (c : C) :
    G.equiv hu (c ⊗ₜ[k] 1) = G.first U c := by
  exact congrArg (fun f => f c) (IsPushout.inl_isoIsPushout_hom _ _
    (CommRingCat.isPushout_tensorProduct k C (Coord X U)) (G.square hu))

lemma equiv_right (hu : IsAffineOpen U) (a : Coord X U) :
    G.equiv hu (1 ⊗ₜ[k] a) = G.g.app U a := by
  exact congrArg (fun f => f a) (IsPushout.inr_isoIsPushout_hom _ _
    (CommRingCat.isPushout_tensorProduct k C (Coord X U)) (G.square hu))

lemma equiv_tmul (hu : IsAffineOpen U) (c : C) (a : Coord X U) :
    G.equiv hu (c ⊗ₜ[k] a) = G.first U c * G.g.app U a := by
  rw [← G.equiv_left hu, ← G.equiv_right hu, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one]

lemma equiv_res (hu : IsAffineOpen U) (hv : IsAffineOpen V) (h : V ≤ U)
    (x : C ⊗[k] Coord X U) :
    locRes G.g h (G.equiv hu x) = G.equiv hv (along C (restr X h) x) := by
  induction x with
  | add a b ha hb => simp [ha, hb]
  | tmul c a =>
    change locRes G.g h (G.equiv hu (c ⊗ₜ[k] a)) = G.equiv hv (c ⊗ₜ[k] restr X h a)
    rw [G.equiv_tmul, G.equiv_tmul, map_mul, locRes_app]
    congr 1
    change (G.first U ≫ G.Z.presheaf.map (homOfLE (G.g.preimage_mono h)).op) c = _
    rw [first, Category.assoc, Scheme.Hom.appLE_map]

variable (H : Grid X D)

lemma equiv_push (hu : IsAffineOpen U) (φ : C →ₐ[k] D) {u : H.Z ⟶ G.Z} {v : H.S ⟶ G.S}
    (eg : u ≫ G.g = H.g) (ef : u ≫ G.f = H.f ≫ v)
    (ev : CommRingCat.ofHom φ.toRingHom ≫ H.e.hom = G.e.hom ≫ v.appTop)
    (x : C ⊗[k] Coord X U) :
    onChart eg U (G.equiv hu x) = H.equiv hu (push (Coord X U) φ x) := by
  induction x with
  | add a b ha hb => simp [ha, hb]
  | tmul c a =>
    rw [push_tmul, G.equiv_tmul, H.equiv_tmul, map_mul, onChart_app]
    congr 1
    change (G.first U ≫ u.appLE _ _ (pre_le eg U)) c =
      (CommRingCat.ofHom φ.toRingHom ≫ H.first U) c
    rw [first, first, Category.assoc, Scheme.Hom.appLE_comp_appLE, ef, Scheme.Hom.comp_appLE,
      ← Category.assoc, ← Category.assoc, ev]
    rfl

end Grid
end Langlands.Ngo.Hitchin.BunDiagonal
