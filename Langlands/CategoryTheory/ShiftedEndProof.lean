import Langlands.CategoryTheory.ShiftedEnd

/-! # Functoriality of the total ring of shifted endomorphisms -/

open CategoryTheory

universe u v w u' v' w'

namespace Langlands.CategoryTheory
namespace ShiftedEnd

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E]
  [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ]
  [∀ i : ℤ, (shiftFunctor C i).Additive] [∀ i : ℤ, (shiftFunctor D i).Additive]
  [∀ i : ℤ, (shiftFunctor E i).Additive]
  {X : C} {Y : D} {Z : E}

lemma hom_ext {R : Type*} [Semiring R] {f g : ShiftedEnd X →+* R}
    (h : ∀ (i : ℤ) (x : ShiftedHom X X i), f (incl X i x) = g (incl X i x)) :
    f = g :=
  DirectSum.ringHom_ext h

lemma incl_mul (i j : ℤ) (f : ShiftedHom X X i) (g : ShiftedHom X X j) :
    incl X i f * incl X j g = incl X (i + j) (g.comp f rfl) :=
  DirectSum.of_mul_of _ _

variable (F : C ⥤ D) [F.Additive] [F.CommShift ℤ] (e : F.obj X ≅ Y)

lemma map_incl (i : ℤ) (f : ShiftedHom X X i) :
    map F e (incl X i f) = incl Y i (e.inv ≫ f.map F ≫ e.hom⟦i⟧') := by
  unfold incl map
  rw [DirectSum.toSemiring_of]
  rfl

lemma map_id (X : C) : map (𝟭 C) (Iso.refl X) = RingHom.id (ShiftedEnd X) := by
  apply hom_ext
  intro i f
  rw [map_incl]
  simp

lemma map_iso (F' : C ⥤ D) [F'.Additive] [F'.CommShift ℤ]
    (τ : F ≅ F') [NatTrans.CommShift τ.hom ℤ] :
    map F' (τ.symm.app X ≪≫ e) = map F e := by
  apply hom_ext
  intro i f
  rw [map_incl, map_incl]
  have h := ShiftedHom.map_naturality_2 f τ
  rw [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀] at h
  rw [← h]
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    Iso.app_hom, Iso.app_inv, Functor.map_comp, Category.assoc]

lemma map_comp (G : D ⥤ E) [G.Additive] [G.CommShift ℤ] (d : G.obj Y ≅ Z) :
    map (F ⋙ G) (G.mapIso e ≪≫ d) = (map G d).comp (map F e) := by
  apply hom_ext
  intro i f
  rw [RingHom.comp_apply, map_incl, map_incl, map_incl, ShiftedHom.comp_map]
  simp only [Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv, Functor.mapIso_hom,
    ShiftedHom.map, Functor.map_comp, Category.assoc, Functor.commShiftIso_hom_naturality_assoc]

end ShiftedEnd

theorem shiftedEnd : ShiftedEndStatement.{u,v,w,u',v',w'} := by
  intro C _ _ _ _ X
  refine ⟨rfl, ShiftedEnd.incl_mul, ShiftedEnd.map_id X, ?_⟩
  intro D _ _ _ _ Y F _ _ e
  refine ⟨ShiftedEnd.map_incl F e, ShiftedEnd.map_iso F e, ?_⟩
  intro E _ _ _ _ Z G _ _ d
  exact ShiftedEnd.map_comp F e G d

end Langlands.CategoryTheory
