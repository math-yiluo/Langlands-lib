import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Equivalence

/-! # A direct mate for opposite induction on full subcategories -/

noncomputable section
open CategoryTheory
universe u v w z

namespace Langlands.Aubert.Twisted

variable {C : Type u} {M : Type v} [Category.{w} C] [Category.{z} M]
  {R Q : C ⥤ M} {I L : M ⥤ C} (p : R ⊣ I) (q : Q ⊣ L)
  (D : C ⥤ C) (E : M ⥤ M)

/-- Transpose the inverse Jacquet comparison followed by the dual of the
opposite counit. Here `L` induces from the opposite parabolic. -/
def directMate (A : M) {X : C} (f : R.obj X ⟶ E.obj (Q.obj (L.obj A))) :
    X ⟶ I.obj (E.obj A) :=
  p.homEquiv X _ (f ≫ E.map (q.counit.app A))

theorem directMate_natural {A B : M} {X Y : C}
    (f : R.obj X ⟶ E.obj (Q.obj (L.obj A))) (g : R.obj Y ⟶ E.obj (Q.obj (L.obj B)))
    (a : A ⟶ B) (b : X ⟶ Y) (h : R.map b ≫ g = f ≫ E.map (Q.map (L.map a))) :
    b ≫ directMate p q E B g = directMate p q E A f ≫ I.map (E.map a) := by
  have hc : Q.map (L.map a) ≫ q.counit.app B = q.counit.app A ≫ a := q.counit.naturality a
  unfold directMate
  rw [← p.homEquiv_naturality_left, ← p.homEquiv_naturality_right, ← Category.assoc,
      h, Category.assoc, ← E.map_comp, hc, E.map_comp, Category.assoc]

variable (P : ObjectProperty C) (S : ObjectProperty M)
  (hD : ∀ X, P X → P (D.obj X)) (hE : ∀ Y, S Y → S (E.obj Y))
  (hQ : ∀ X, P X → S (Q.obj X)) (hL : ∀ Y, S Y → P (L.obj Y))
  (hI : ∀ Y, S Y → P (I.obj Y))
  (J : P.ι ⋙ Q ⋙ E ≅ P.ι ⋙ D ⋙ R)

/-- Endofunctor induced on a preserved full subcategory. -/
abbrev onProperty (F : C ⥤ C) (U : ObjectProperty C) (h : ∀ X, U X → U (F.obj X)) :=
  U.lift (U.ι ⋙ F) (fun X => h X.obj X.property)

private theorem mapOn_bijective (F : C ⥤ C) (U : ObjectProperty C)
    (h : ∀ X, U X → U (F.obj X)) [(onProperty F U h).Full] [(onProperty F U h).Faithful]
    {X Y : C} (hX : U X) (hY : U Y) :
    Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) := by
  let A : U.FullSubcategory := ⟨X, hX⟩
  let B : U.FullSubcategory := ⟨Y, hY⟩
  let H := onProperty F U h
  constructor
  · intro f g e
    have eq : (ObjectProperty.homMk f : A ⟶ B) = ObjectProperty.homMk g :=
      H.map_injective (U.ι.map_injective e)
    exact congrArg U.ι.map eq
  · intro f
    obtain ⟨g, hg⟩ := H.map_surjective (ObjectProperty.homMk f : H.obj A ⟶ H.obj B)
    exact ⟨g.hom, congrArg U.ι.map hg⟩

variable [(onProperty D P hD).IsEquivalence] [(onProperty E S hE).Full]
  [(onProperty E S hE).Faithful]

include hQ hL hE in
private theorem directMate_bijective (A : S.FullSubcategory) (X : P.FullSubcategory) :
    Function.Bijective (fun g : X.obj ⟶ L.obj A.obj => D.map g ≫
      directMate p q E A.obj (X := D.obj (L.obj A.obj))
        (J.inv.app ⟨_, hL _ A.property⟩)) := by
  have eq : (fun g : X.obj ⟶ L.obj A.obj => D.map g ≫
      directMate p q E A.obj (X := D.obj (L.obj A.obj))
        (J.inv.app ⟨_, hL _ A.property⟩)) =
      (p.homEquiv (D.obj X.obj) (E.obj A.obj)) ∘
        ((J.app X).homFromEquiv (Z := E.obj A.obj)) ∘
        (E.map : (Q.obj X.obj ⟶ A.obj) → _) ∘ (q.homEquiv X.obj A.obj).symm := by
    funext g
    have h := J.inv.naturality (ObjectProperty.homMk g : X ⟶ ⟨_, hL _ A.property⟩)
    change R.map (D.map g) ≫ J.inv.app ⟨_, hL _ A.property⟩ =
      J.inv.app X ≫ E.map (Q.map g) at h
    change _ = p.homEquiv _ _ (J.inv.app X ≫ E.map ((q.homEquiv _ _).symm g))
    unfold directMate
    rw [← p.homEquiv_naturality_left, ← Category.assoc, h, Category.assoc,
        ← E.map_comp, q.homEquiv_counit]
    rfl
  rw [eq]
  exact (p.homEquiv _ _).bijective.comp (((J.app X).homFromEquiv).bijective.comp
    ((mapOn_bijective E S hE (hQ _ X.property) A.property).comp (q.homEquiv _ _).symm.bijective))

include hQ hL hI hD hE in
theorem directMate_isIso (A : S.FullSubcategory) :
    IsIso (directMate p q E A.obj (X := D.obj (L.obj A.obj))
      (J.inv.app ⟨_, hL _ A.property⟩)) := by
  let X : P.FullSubcategory := ⟨L.obj A.obj, hL _ A.property⟩
  let Y : P.FullSubcategory := ⟨I.obj (E.obj A.obj), hI _ (hE _ A.property)⟩
  let H := onProperty D P hD
  let W := H.objPreimage Y
  let e : D.obj W.obj ≅ I.obj (E.obj A.obj) := P.ι.mapIso (H.objObjPreimageIso Y)
  let a := directMate p q E A.obj (X := D.obj (L.obj A.obj)) (J.inv.app X)
  have hb := directMate_bijective p q D E P S hE hQ hL J A
  obtain ⟨g, hg⟩ := (hb W).surjective e.hom
  change D.map g ≫ a = e.hom at hg
  let b := e.inv ≫ D.map g
  have hba : b ≫ a = 𝟙 _ := by
    unfold b
    rw [Category.assoc, hg, e.inv_hom_id]
  obtain ⟨f, hf⟩ := (mapOn_bijective D P hD X.property X.property).surjective (a ≫ b)
  have he : f = 𝟙 X.obj := by
    apply (hb X).injective
    change D.map f ≫ a = D.map (𝟙 X.obj) ≫ a
    rw [hf, Category.assoc, hba, Category.comp_id, D.map_id, Category.id_comp]
  exact ⟨⟨b, hf.symm.trans ((congrArg D.map he).trans (D.map_id _)), hba⟩⟩

/-- Natural comparison obtained by taking the direct mate on the subcategories
preserved by the functors. Only the ambient duality needs essential surjectivity. -/
def directInductionIso : S.ι ⋙ L ⋙ D ≅ S.ι ⋙ E ⋙ I := by
  let j (A : S.FullSubcategory) := directMate p q E A.obj (X := D.obj (L.obj A.obj))
    (J.inv.app ⟨_, hL _ A.property⟩)
  have hj (A : S.FullSubcategory) : IsIso (j A) :=
    directMate_isIso p q D E P S hD hE hQ hL hI J A
  refine NatIso.ofComponents (fun A => asIso (j A)) ?_
  intro A B a
  exact directMate_natural p q E (J.inv.app ⟨_, hL _ A.property⟩)
    (J.inv.app ⟨_, hL _ B.property⟩) a.hom (D.map (L.map a.hom))
    (J.inv.naturality (ObjectProperty.homMk (L.map a.hom) :
      (⟨_, hL _ A.property⟩ : P.FullSubcategory) ⟶ ⟨_, hL _ B.property⟩))

end Langlands.Aubert.Twisted
