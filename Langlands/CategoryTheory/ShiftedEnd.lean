import Mathlib.CategoryTheory.Shift.ShiftedHom
import Mathlib.Algebra.DirectSum.Ring

/-! # Total ring of shifted endomorphisms -/

noncomputable section

universe u v w u' v' w'

open CategoryTheory
open scoped DirectSum

namespace Langlands.CategoryTheory

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
  [Preadditive C] [Preadditive D] [∀ i : ℤ, (shiftFunctor C i).Additive]
  [∀ i : ℤ, (shiftFunctor D i).Additive]

/-- Shifted endomorphisms with finite degree support. -/
abbrev ShiftedEnd (X : C) := ⨁ i : ℤ, ShiftedHom X X i

namespace ShiftedEnd

variable (X : C)

omit [∀ i : ℤ, (shiftFunctor C i).Additive] [Preadditive C] in
private lemma mkComp {i j n : ℤ} (f : ShiftedHom X X i) (g : ShiftedHom X X j)
    (h : j + i = n) :
    GradedMonoid.mk (A := fun k : ℤ => ShiftedHom X X k) (j + i) (f.comp g rfl) =
      GradedMonoid.mk n (f.comp g h) := by
  subst n
  rfl

instance gradedOne : GradedMonoid.GOne (fun i : ℤ => ShiftedHom X X i) where
  one := ShiftedHom.mk₀ 0 rfl (𝟙 X)

/-- Multiplication applies the right factor first, then shifts the left factor. -/
instance gradedMul : GradedMonoid.GMul (fun i : ℤ => ShiftedHom X X i) where
  mul f g := ShiftedHom.comp g f rfl

instance gradedRing : DirectSum.GRing (fun i : ℤ => ShiftedHom X X i) where
  one_mul := by
    rintro ⟨i, f⟩
    exact (mkComp X f (ShiftedHom.mk₀ 0 rfl (𝟙 X)) (zero_add i)).trans
      (congrArg (GradedMonoid.mk i) (ShiftedHom.comp_mk₀_id f 0 rfl))
  mul_one := by
    rintro ⟨i, f⟩
    exact (mkComp X (ShiftedHom.mk₀ 0 rfl (𝟙 X)) f (add_zero i)).trans
      (congrArg (GradedMonoid.mk i) (ShiftedHom.mk₀_id_comp 0 rfl f))
  mul_assoc := by
    rintro ⟨i, f⟩ ⟨j, g⟩ ⟨k, h⟩
    exact (mkComp X h (ShiftedHom.comp g f rfl) (add_assoc i j k)).trans
      (congrArg (GradedMonoid.mk _) (ShiftedHom.comp_assoc h g f rfl rfl (add_assoc i j k)).symm)
  mul_zero f := ShiftedHom.zero_comp X _ f rfl
  zero_mul f := ShiftedHom.comp_zero X f rfl
  mul_add f g h := ShiftedHom.add_comp g h f rfl
  add_mul f g h := ShiftedHom.comp_add h f g rfl
  natCast n := n • ShiftedHom.mk₀ 0 rfl (𝟙 X)
  natCast_zero := zero_smul _ _
  natCast_succ n := succ_nsmul _ _
  intCast n := n • ShiftedHom.mk₀ 0 rfl (𝟙 X)
  intCast_ofNat n := natCast_zsmul _ _
  intCast_negSucc_ofNat n := negSucc_zsmul _ _

/-- The homogeneous inclusion. -/
def incl (i : ℤ) : ShiftedHom X X i →+ ShiftedEnd X :=
  DirectSum.of (fun k : ℤ => ShiftedHom X X k) i

variable {X} {Y : D} (F : C ⥤ D) [F.Additive] [F.CommShift ℤ] (e : F.obj X ≅ Y)

/-- The degreewise action of a functor with a chosen comparison at the object. -/
def onDegree (i : ℤ) : ShiftedHom X X i →+ ShiftedHom Y Y i where
  toFun f := e.inv ≫ ShiftedHom.map f F ≫ e.hom⟦i⟧'
  map_zero' := by simp
  map_add' f g := by simp [Preadditive.add_comp, Preadditive.comp_add]

omit [∀ i : ℤ, (shiftFunctor C i).Additive] [∀ i : ℤ, (shiftFunctor D i).Additive] in
private lemma onDegree_comp {i j : ℤ} (f : ShiftedHom X X i) (g : ShiftedHom X X j) :
    onDegree F e (i + j) (g.comp f rfl) =
      (onDegree F e j g).comp (onDegree F e i f) rfl := by
  change e.inv ≫ (g.comp f rfl).map F ≫ e.hom⟦i + j⟧' =
    ShiftedHom.comp (e.inv ≫ g.map F ≫ e.hom⟦j⟧') (e.inv ≫ f.map F ≫ e.hom⟦i⟧') rfl
  rw [ShiftedHom.map_comp]
  simp only [ShiftedHom.comp, Functor.map_comp, Category.assoc]
  rw [← (shiftFunctor D j).map_comp_assoc, Iso.hom_inv_id, (shiftFunctor D j).map_id,
    Category.id_comp, ← (shiftFunctorAdd' D i j _ rfl).inv.naturality e.hom]
  rfl

/-- The ring map induced by an additive functor commuting with shifts. -/
def map : ShiftedEnd X →+* ShiftedEnd Y :=
  DirectSum.toSemiring (fun i => (incl Y i).comp (onDegree F e i))
    (by
      change incl Y 0 (onDegree F e 0 (.mk₀ 0 rfl (𝟙 X))) = incl Y 0 (.mk₀ 0 rfl (𝟙 Y))
      congr 1
      change e.inv ≫ (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 X)).map F ≫ e.hom⟦(0 : ℤ)⟧' = _
      rw [ShiftedHom.map_mk₀, F.map_id, ShiftedHom.mk₀, ShiftedHom.mk₀,
        Category.id_comp, Category.id_comp, ← NatTrans.naturality]
      simp)
    (by
      intro i j f g
      change incl Y (i + j) (onDegree F e _ (ShiftedHom.comp g f rfl)) =
        incl Y i (onDegree F e i f) * incl Y j (onDegree F e j g)
      rw [onDegree_comp]
      exact (DirectSum.of_mul_of _ _).symm)

end ShiftedEnd

open ShiftedEnd

/-- Homogeneous formulas and functoriality for the total ring, including
invariance under an isomorphism of the functors respecting shifts. -/
def ShiftedEndStatement : Prop :=
  ∀ (C : Type u) [Category.{u'} C] [Preadditive C] [HasShift C ℤ]
    [∀ i : ℤ, (shiftFunctor C i).Additive] (X : C),
    (incl X 0 (.mk₀ 0 rfl (𝟙 X)) = 1) ∧
    (∀ (i j : ℤ) (f : ShiftedHom X X i) (g : ShiftedHom X X j),
      incl X i f * incl X j g = incl X (i + j) (g.comp f rfl)) ∧
    (ShiftedEnd.map (𝟭 C) (Iso.refl X) = RingHom.id (ShiftedEnd X)) ∧
    ∀ (D : Type v) [Category.{v'} D] [Preadditive D] [HasShift D ℤ]
      [∀ i : ℤ, (shiftFunctor D i).Additive] (Y : D)
      (F : C ⥤ D) [F.Additive] [F.CommShift ℤ] (e : F.obj X ≅ Y),
      (∀ (i : ℤ) (f : ShiftedHom X X i),
        ShiftedEnd.map F e (incl X i f) = incl Y i (e.inv ≫ f.map F ≫ e.hom⟦i⟧')) ∧
      (∀ (F' : C ⥤ D) [F'.Additive] [F'.CommShift ℤ]
        (τ : F ≅ F') [NatTrans.CommShift τ.hom ℤ],
        ShiftedEnd.map F' ((τ.symm.app X) ≪≫ e) = ShiftedEnd.map F e) ∧
      ∀ (E : Type w) [Category.{w'} E] [Preadditive E] [HasShift E ℤ]
        [∀ i : ℤ, (shiftFunctor E i).Additive] (Z : E)
        (G : D ⥤ E) [G.Additive] [G.CommShift ℤ] (d : G.obj Y ≅ Z),
        ShiftedEnd.map (F ⋙ G) (G.mapIso e ≪≫ d) =
          (ShiftedEnd.map G d).comp (ShiftedEnd.map F e)

end Langlands.CategoryTheory
