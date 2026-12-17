import Langlands.GroupScheme.TorsorCartier.Affine

/-! # Gluing on points of tests over either piece -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Langlands.GroupScheme.FppfTorsor.Cartier

variable {S : Scheme.{u}} {U D K T V X Y : Over S} {i : K ⟶ U} {j : K ⟶ D}

lemma affine_tensor (X Y : Over S) [IsAffineHom X.hom] [IsAffineHom Y.hom] :
    IsAffineHom (X ⊗ Y).hom := by
  rw [← Over.w (snd X Y)]
  have : IsAffineHom (snd X Y).left := by
    exact MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ ‹IsAffineHom X.hom›
  infer_instance

lemma flat_tensor (X Y : Over S) [Flat X.hom] [Flat Y.hom] : Flat (X ⊗ Y).hom := by
  rw [← Over.w (snd X Y)]
  have : Flat (snd X Y).left := inferInstanceAs (Flat (Limits.pullback.snd X.hom Y.hom))
  infer_instance

/-- A natural operation on points of test schemes equipped with a map to `U`. -/
structure LocalMap (U X Y : Over S) where
  eval : ∀ {T : Over S}, (T ⟶ U) → (T ⟶ X) → (T ⟶ Y)
  natural : ∀ {T V : Over S} (a : T ⟶ U) (t : V ⟶ T) (x : T ⟶ X),
    t ≫ eval a x = eval (t ≫ a) (t ≫ x)

namespace LocalMap

variable (F : LocalMap U X Y)

def hom := F.eval (snd X U) (fst X U)

lemma lift_hom (a : T ⟶ U) (x : T ⟶ X) : lift x a ≫ F.hom = F.eval a x := by
  rw [hom, F.natural, lift_fst, lift_snd]

def Realizes (f : X ⟶ Y) : Prop := ∀ {T : Over S} (a : T ⟶ U) (x : T ⟶ X),
  x ≫ f = F.eval a x

lemma realizes_iff (f : X ⟶ Y) : F.Realizes f ↔ (fst X U).left ≫ f.left = F.hom.left := by
  constructor
  · intro h
    exact congrArg CommaMorphism.left (h (snd X U) (fst X U))
  · intro h T a x
    have he : fst X U ≫ f = F.hom := Over.OverMorphism.ext h
    rw [← F.lift_hom a x, ← he, ← Category.assoc, lift_fst]

def ofHom (U : Over S) (f : X ⟶ Y) : LocalMap U X Y where
  eval _ x := x ≫ f
  natural _ _ _ := (Category.assoc _ _ _).symm

/-- Compatibility of two operations on all tests mapping to the overlap. -/
def Agree (i : K ⟶ U) (j : K ⟶ D) (H : LocalMap D X Y) : Prop :=
  ∀ {T : Over S} (a : T ⟶ K) (x : T ⟶ X), F.eval (a ≫ i) x = H.eval (a ≫ j) x

private abbrev res (X : Over S) (i : K ⟶ U) := lift (fst X K) (snd X K ≫ i)

private lemma square (X : Over S) (i : K ⟶ U) :
    IsPullback (res X i).left (snd X K).left (snd X U).left i.left := by
  have w : (res X i).left ≫ (snd X U).left = (snd X K).left ≫ i.left :=
    congrArg CommaMorphism.left (lift_snd (fst X K) (snd X K ≫ i))
  have r : IsPullback (fst X U).left (snd X U).left X.hom U.hom :=
    IsPullback.of_hasPullback X.hom U.hom
  apply IsPullback.of_right _ w r
  rw [Over.w i, show (res X i).left ≫ (fst X U).left = (fst X K).left from
    congrArg CommaMorphism.left (lift_fst (fst X K) (snd X K ≫ i))]
  exact IsPullback.of_hasPullback X.hom K.hom

variable [IsAffineHom X.hom] [Flat X.hom] [IsAffineHom Y.hom]

lemma glue (h : AffineArrows i j) (H : LocalMap D X Y) (hc : F.Agree i j H) :
    ∃! f : X ⟶ Y, F.Realizes f ∧ H.Realizes f := by
  have w : res X i ≫ F.hom = res X j ≫ H.hom := by
    rw [res, res, lift_hom, lift_hom, hc]
  have v : res X i ≫ fst X U = res X j ≫ fst X D := by rw [res, res, lift_fst, lift_fst]
  obtain ⟨f, ⟨hf, hl, hr⟩, hu⟩ := h X Y (Over.mk (snd X U).left) (Over.mk (snd X D).left)
    (Over.mk (snd X K).left) (res X i).left (res X j).left (fst X U).left (fst X D).left
    inferInstance inferInstance inferInstance (IsPullback.of_hasPullback X.hom U.hom)
    (IsPullback.of_hasPullback X.hom D.hom) (square X i) (square X j)
    (congrArg CommaMorphism.left v) F.hom.left H.hom.left
    ((Over.w F.hom).trans (Over.w (snd X U)).symm)
    ((Over.w H.hom).trans (Over.w (snd X D)).symm) (congrArg CommaMorphism.left w)
  exact ⟨Over.homMk f hf, ⟨(F.realizes_iff _).mpr hl, (H.realizes_iff _).mpr hr⟩,
    fun g hg => Over.OverMorphism.ext (hu _ ⟨Over.w g, (F.realizes_iff g).mp hg.1,
      (H.realizes_iff g).mp hg.2⟩)⟩

end LocalMap

namespace AffineArrows
variable (h : AffineArrows i j) [IsAffineHom X.hom] [Flat X.hom] [IsAffineHom Y.hom]

include h in
lemma ext {f g : X ⟶ Y}
    (hu : ∀ {T : Over S}, (T ⟶ U) → ∀ x : T ⟶ X, x ≫ f = x ≫ g)
    (hd : ∀ {T : Over S}, (T ⟶ D) → ∀ x : T ⟶ X, x ≫ f = x ≫ g) : f = g := by
  apply ((LocalMap.ofHom U g).glue h (LocalMap.ofHom D g) (fun _ _ => rfl)).unique
  · exact ⟨hu, hd⟩
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Local solution of the equation `x ≫ f = y` on all tests mapping to `U`. -/
def InvertibleOn (U : Over S) (f : X ⟶ Y) : Prop :=
  ∀ {T : Over S}, (T ⟶ U) → ∀ y : T ⟶ Y, ∃! x : T ⟶ X, x ≫ f = y

variable {f : X ⟶ Y}

def InvertibleOn.inverse (p : InvertibleOn U f) : LocalMap U Y X where
  eval a y := (p a y).exists.choose
  natural a t y := by
    apply (p (t ≫ a) (t ≫ y)).unique _ (p (t ≫ a) (t ≫ y)).exists.choose_spec
    rw [Category.assoc, (p a y).exists.choose_spec]

omit [IsAffineHom X.hom] [Flat X.hom] [IsAffineHom Y.hom] in
lemma InvertibleOn.spec (p : InvertibleOn U f) (a : T ⟶ U) (y : T ⟶ Y) :
    p.inverse.eval a y ≫ f = y := (p a y).exists.choose_spec

include h in
lemma isIso [Flat Y.hom] (hu : InvertibleOn U f) (hd : InvertibleOn D f) : IsIso f := by
  obtain ⟨g, ⟨hgu, hgd⟩, _⟩ := hu.inverse.glue h hd.inverse
    (fun a y => (hu (a ≫ i) y).unique (hu.spec _ _) (hd.spec _ _))
  refine ⟨g, h.ext ?_ ?_, h.ext ?_ ?_⟩
  · intro T a x
    rw [← Category.assoc, hgu a, Category.comp_id]
    exact (hu a _).unique (hu.spec _ _) rfl
  · intro T a x
    rw [← Category.assoc, hgd a, Category.comp_id]
    exact (hd a _).unique (hd.spec _ _) rfl
  · intro T a y
    rw [← Category.assoc, hgu a, hu.spec, Category.comp_id]
  · intro T a y
    rw [← Category.assoc, hgd a, hd.spec, Category.comp_id]

end AffineArrows
end Langlands.GroupScheme.FppfTorsor.Cartier
