import Langlands.Ngo.Hitchin.BunDiagonal.GlueSections
import Langlands.Ngo.Hitchin.BunDiagonal.TorsorModel

/-! # Affine parameters and their product squares -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

namespace Langlands.Ngo.Hitchin.BunDiagonal

variable {k C D : Type u} [Field k] [CommRing C] [Algebra k C] [CommRing D] [Algebra k D]
  (X T : Over (Spec (.of k)))

lemma coord_top : CommRingCat.ofHom (algebraMap k (Coord T ⊤)) =
    (Scheme.ΓSpecIso (.of k)).inv ≫ T.hom.appTop := by
  change (Scheme.ΓSpecIso (.of k)).inv ≫ T.hom.appLE ⊤ ⊤ le_top = _
  exact congrArg ((Scheme.ΓSpecIso (.of k)).inv ≫ ·) (Scheme.Hom.appLE_eq_app (f := T.hom) (U := ⊤))

/-- A choice of coordinates for a test over the parameter scheme. -/
structure Test (S : Over T.left) (C : Type u) [CommRing C] [Algebra k C] where
  c : Coord T ⊤ →ₐ[k] C
  e : CommRingCat.of C ≅ Γ(S.left, ⊤)
  ev : CommRingCat.ofHom c.toRingHom ≫ e.hom = S.hom.appTop

abbrev testBase (S : Over T.left) : Over (Spec (.of k)) := Over.mk (S.hom ≫ T.hom)

def standard (S : Over T.left) : Test T S (Coord (testBase T S) ⊤) where
  c := { S.hom.appTop.hom with
    commutes' := fun r => by
      have e : CommRingCat.ofHom (algebraMap k (Coord T ⊤)) ≫ S.hom.appTop =
          CommRingCat.ofHom (algebraMap k (Coord (testBase T S) ⊤)) := by
        rw [coord_top, coord_top, Category.assoc, ← Scheme.Hom.comp_appTop]
        rfl
      exact congrArg (fun f => f r) e }
  e := Iso.refl _
  ev := Category.comp_id _

variable [IsAffine T.left]

abbrev realize (d : Coord T ⊤ →ₐ[k] D) : Over T.left :=
  Over.mk (Spec.map (CommRingCat.ofHom d.toRingHom) ≫ T.left.isoSpec.inv)

instance (d : Coord T ⊤ →ₐ[k] D) : IsAffine (realize T d).left :=
  inferInstanceAs (IsAffine (Spec (.of D)))

lemma realize_fp (d : Coord T ⊤ →ₐ[k] D) (h : d.toRingHom.FinitePresentation) :
    LocallyOfFinitePresentation (realize T d).hom := by
  have : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom d.toRingHom)) :=
    (LocallyOfFinitePresentation.SpecMap_iff _).mpr h
  exact locallyOfFinitePresentation_comp _ T.left.isoSpec.inv

def specTest (d : Coord T ⊤ →ₐ[k] D) : Test T (realize T d) D where
  c := d
  e := (Scheme.ΓSpecIso (.of D)).symm
  ev := by
    have e : T.left.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(T.left, ⊤)).inv := by
      rw [← cancel_epi (Scheme.ΓSpecIso Γ(T.left, ⊤)).hom, ← Scheme.toSpecΓ_appTop,
        ← Scheme.Hom.comp_appTop, Scheme.isoSpec_inv_toSpecΓ]
      simp
    change _ ≫ (Scheme.ΓSpecIso (.of D)).inv =
      (Spec.map (CommRingCat.ofHom d.toRingHom) ≫ T.left.isoSpec.inv).appTop
    rw [Scheme.Hom.comp_appTop, e]
    exact Scheme.ΓSpecIso_inv_naturality _

variable {T} {S : Over T.left} (P : Test T S C) (d : Coord T ⊤ →ₐ[k] D)

namespace Test

omit [IsAffine T.left] in
lemma compat : CommRingCat.ofHom (algebraMap k C) ≫ P.e.hom =
    (Scheme.ΓSpecIso (.of k)).inv ≫ (S.hom ≫ T.hom).appTop := by
  have e : CommRingCat.ofHom (algebraMap k (Coord T ⊤)) ≫ CommRingCat.ofHom P.c.toRingHom =
      CommRingCat.ofHom (algebraMap k C) := by
    apply CommRingCat.hom_ext
    exact RingHom.ext P.c.commutes
  rw [← e, Category.assoc, P.ev, coord_top, Category.assoc, Scheme.Hom.comp_appTop]

lemma pull (a : S ⟶ realize T d) : ∃ φ : D →ₐ[k] C, φ.comp d = P.c ∧
    CommRingCat.ofHom φ.toRingHom ≫ P.e.hom = (specTest T d).e.hom ≫ a.left.appTop := by
  let p := (specTest T d).e.hom ≫ a.left.appTop ≫ P.e.inv
  have e : CommRingCat.ofHom d.toRingHom ≫ p = CommRingCat.ofHom P.c.toRingHom := by
    have h : CommRingCat.ofHom d.toRingHom ≫ (specTest T d).e.hom = (realize T d).hom.appTop :=
      (specTest T d).ev
    unfold p
    rw [← cancel_mono P.e.hom, P.ev, Category.assoc, Category.assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id, ← Category.assoc, h,
      ← Scheme.Hom.comp_appTop, Over.w]
  have ec (r : Coord T ⊤) : p (d r) = P.c r := congrArg (fun f => f r) e
  let φ : D →ₐ[k] C := { p.hom with
    commutes' := fun r => by
      change p (algebraMap k D r) = _
      rw [← d.commutes, ec, P.c.commutes] }
  refine ⟨φ, AlgHom.ext ec, ?_⟩
  change p ≫ P.e.hom = _
  simp [p]

lemma lift (φ : D →ₐ[k] C) (h : φ.comp d = P.c) : ∃ a : S ⟶ realize T d,
    CommRingCat.ofHom φ.toRingHom ≫ P.e.hom = (specTest T d).e.hom ≫ a.left.appTop := by
  let p := CommRingCat.ofHom φ.toRingHom ≫ P.e.hom
  let f := (ΓSpec.adjunction.homEquiv S.left (op (.of D))) p.op
  have e : (specTest T d).e.hom ≫ f.appTop = p := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv p
  have h₁ : CommRingCat.ofHom d.toRingHom ≫ (specTest T d).e.hom = (realize T d).hom.appTop :=
    (specTest T d).ev
  have h₂ : CommRingCat.ofHom d.toRingHom ≫ CommRingCat.ofHom φ.toRingHom =
      CommRingCat.ofHom P.c.toRingHom := by rw [← h]; rfl
  have he : f ≫ (realize T d).hom = S.hom := by
    apply ext_of_isAffine
    rw [Scheme.Hom.comp_appTop, ← h₁, Category.assoc, e]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P.e.hom) h₂).trans P.ev)
  exact ⟨Over.homMk f he, e.symm⟩

end Test

variable (T)

abbrev mainGrid : Grid X (Coord T ⊤) where
  S := T.left
  s := T.hom
  Z := (curve X T).left
  f := (curve X T).hom
  g := pullback.snd T.hom X.hom
  pb := IsPullback.of_hasPullback _ _
  e := Iso.refl _
  compat := (Category.comp_id _).trans (coord_top T)

variable {T} [IsAffine S.left]

abbrev Test.grid : Grid X C where
  S := S.left
  s := S.hom ≫ T.hom
  Z := (family (curve X T) S).left
  f := pullback.fst S.hom (curve X T).hom
  g := (family (curve X T) S).hom ≫ (mainGrid X T).g
  pb := (IsPullback.of_hasPullback _ _).paste_vert (mainGrid X T).pb
  e := P.e
  compat := P.compat

abbrev Test.change : Grid.Change (P.grid X) (mainGrid X T) P.c where
  u := (family (curve X T) S).hom
  v := S.hom
  eg := rfl
  ef := pullback.condition.symm
  ev := P.ev.trans (Category.id_comp _).symm

abbrev Test.map (a : S ⟶ realize T d) {φ : D →ₐ[k] C}
    (h : CommRingCat.ofHom φ.toRingHom ≫ P.e.hom = (specTest T d).e.hom ≫ a.left.appTop) :
    Grid.Change (P.grid X) ((specTest T d).grid X) φ where
  u := ((Over.pullback (curve X T).hom).map a).left
  v := a.left
  eg := by
    change _ ≫ (family (curve X T) (realize T d)).hom ≫ (mainGrid X T).g = _
    rw [← Category.assoc, Over.w]
  ef := by exact pullback.lift_fst _ _ _
  ev := h

end Langlands.Ngo.Hitchin.BunDiagonal
