import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Flat.IsBaseChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-! # Flat extension of a pullback of rings -/

open CategoryTheory CategoryTheory.Limits

noncomputable section
universe u
namespace Langlands.CommutativeAlgebra.BeauvilleLaszlo

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {A B P X Y Z P' X' Y' Z' : CommRingCat.{u}}

/-- Regard a compatible ring map as linear over the specified base. -/
def linear (s : A ⟶ X) (t : A ⟶ Y) (f : X ⟶ Y) (hf : s ≫ f = t) :
    letI := s.hom.toAlgebra
    letI := t.hom.toAlgebra
    X →ₗ[A] Y := by
  letI := s.hom.toAlgebra
  letI := t.hom.toAlgebra
  exact { __ := f.hom.toAddMonoidHom
          map_smul' := fun a x => by
            change f (s a * x) = t a * f x
            rw [map_mul, ← hf]; rfl }

lemma pushout_iff_baseChange (i : A ⟶ B) (s : A ⟶ X) (t : B ⟶ Y) (f : X ⟶ Y)
    (hf : s ≫ f = i ≫ t) :
    letI := i.hom.toAlgebra
    letI := s.hom.toAlgebra
    letI := t.hom.toAlgebra
    letI := (i ≫ t).hom.toAlgebra
    letI : IsScalarTower A B Y := IsScalarTower.of_algebraMap_eq' rfl
    IsPushout i s t f ↔ IsBaseChange B (linear s (i ≫ t) f hf) := by
  let := i.hom.toAlgebra
  let := s.hom.toAlgebra
  let := t.hom.toAlgebra
  let := (i ≫ t).hom.toAlgebra
  let : IsScalarTower A B Y := IsScalarTower.of_algebraMap_eq' rfl
  let := f.hom.toAlgebra
  let : IsScalarTower A X Y := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hf.symm)
  exact (CommRingCat.isPushout_iff_isPushout (R := A) (S := X) (R' := B) (S' := Y)).trans
    (Algebra.isPushout_iff A B X Y)

private lemma exact_of_pullback (p : A ⟶ P) (x : A ⟶ X) (y : A ⟶ Y) (z : A ⟶ Z)
    {f : P ⟶ X} {g : P ⟶ Y} {e : X ⟶ Z} {d : Y ⟶ Z}
    (h : IsPullback f g e d) (hf : p ≫ f = x) (hg : p ≫ g = y)
    (he : x ≫ e = z) (hd : y ≫ d = z) :
    letI := p.hom.toAlgebra
    letI := x.hom.toAlgebra
    letI := y.hom.toAlgebra
    letI := z.hom.toAlgebra
    let u := (linear p x f hf).prod (linear p y g hg)
    let v := (linear x z e he).coprod (-(linear y z d hd))
    Function.Exact u v ∧ Function.Injective u := by
  let := p.hom.toAlgebra
  let := x.hom.toAlgebra
  let := y.hom.toAlgebra
  let := z.hom.toAlgebra
  refine ⟨?_, fun a b hab => Types.ext_of_isPullback (h.map (forget CommRingCat))
    (congrArg Prod.fst hab) (congrArg Prod.snd hab)⟩
  rintro ⟨a, b⟩
  change e a + -d b = 0 ↔ ∃ r, (f r, g r) = (a, b)
  rw [← sub_eq_add_neg, sub_eq_zero]
  constructor
  · intro hab
    obtain ⟨r, hr, hr'⟩ := Types.exists_of_isPullback (h.map (forget CommRingCat)) a b hab
    exact ⟨r, Prod.ext hr hr'⟩
  · rintro ⟨r, h'⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    exact congrArg (fun l : P ⟶ Z => l r) h.w

/-- If the three rings in a cospan are extended by a flat algebra,
then the induced map of pullbacks is an extension by this algebra as well. -/
lemma pushout_pullbacks (i : A ⟶ B) (hi : i.hom.Flat)
    (p : A ⟶ P) (x : A ⟶ X) (y : A ⟶ Y) (z : A ⟶ Z)
    (p' : B ⟶ P') (x' : B ⟶ X') (y' : B ⟶ Y') (z' : B ⟶ Z')
    {f : P ⟶ X} {g : P ⟶ Y} {e : X ⟶ Z} {d : Y ⟶ Z}
    {f' : P' ⟶ X'} {g' : P' ⟶ Y'} {e' : X' ⟶ Z'} {d' : Y' ⟶ Z'}
    (h : IsPullback f g e d) (h' : IsPullback f' g' e' d')
    (hf : p ≫ f = x) (hg : p ≫ g = y) (he : x ≫ e = z) (hd : y ≫ d = z)
    (hf' : p' ≫ f' = x') (hg' : p' ≫ g' = y') (he' : x' ≫ e' = z') (hd' : y' ≫ d' = z')
    (a : P ⟶ P') (b : X ⟶ X') (c : Y ⟶ Y') (l : Z ⟶ Z')
    (ha : p ≫ a = i ≫ p') (hb : IsPushout i x x' b) (hc : IsPushout i y y' c)
    (hl : IsPushout i z z' l) (wf : f ≫ b = a ≫ f') (wg : g ≫ c = a ≫ g')
    (we : e ≫ l = b ≫ e') (wd : d ≫ l = c ≫ d') : IsPushout i p p' a := by
  let := i.hom.toAlgebra
  let := p.hom.toAlgebra
  let := x.hom.toAlgebra
  let := y.hom.toAlgebra
  let := z.hom.toAlgebra
  let := p'.hom.toAlgebra
  let := x'.hom.toAlgebra
  let := y'.hom.toAlgebra
  let := z'.hom.toAlgebra
  let := (i ≫ p').hom.toAlgebra
  let := (i ≫ x').hom.toAlgebra
  let := (i ≫ y').hom.toAlgebra
  let := (i ≫ z').hom.toAlgebra
  let : IsScalarTower A B P' := .of_algebraMap_eq' rfl
  let : IsScalarTower A B X' := .of_algebraMap_eq' rfl
  let : IsScalarTower A B Y' := .of_algebraMap_eq' rfl
  let : IsScalarTower A B Z' := .of_algebraMap_eq' rfl
  have : Module.Flat A B := hi
  have h₁ := exact_of_pullback p x y z h hf hg he hd
  have h₂ := exact_of_pullback p' x' y' z' h' hf' hg' he' hd'
  have hX := (pushout_iff_baseChange i x x' b hb.w.symm).mp hb
  have hY := (pushout_iff_baseChange i y y' c hc.w.symm).mp hc
  have hZ := (pushout_iff_baseChange i z z' l hl.w.symm).mp hl
  apply (pushout_iff_baseChange i p p' a ha).mpr
  refine IsBaseChange.of_left_exact B _ _ _ ?_ ?_ (IsBaseChange.prodMap _ _ hX hY) hZ
    h₁.1 h₁.2 h₂.1 h₂.2
  · apply LinearMap.ext
    intro r
    exact Prod.ext (congrArg (fun k : P ⟶ X' => k r) wf) (congrArg (fun k : P ⟶ Y' => k r) wg)
  · apply LinearMap.ext
    rintro ⟨r, s⟩
    change l (e r + -d s) = e' (b r) + -d' (c s)
    rw [map_add, map_neg]
    exact congrArg₂ (fun v w : Z' => v + -w) (congrArg (fun k : X ⟶ Z' => k r) we)
      (congrArg (fun k : Y ⟶ Z' => k s) wd)

end Langlands.CommutativeAlgebra.BeauvilleLaszlo
