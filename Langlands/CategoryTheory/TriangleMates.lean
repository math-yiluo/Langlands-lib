import Langlands.CategoryTheory.TriangleAdjunction
import WeilConjectures.Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Taking mates and evaluating triangle vertices
-/

open CategoryTheory CategoryTheory.Functor Pretriangulated

namespace Langlands.DerivedCone

/-- The component formula for an inverse mate, written with the units and counits. -/
theorem inverseMate_app {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    {L : A ⥤ B} {R : B ⥤ A} {P : C ⥤ D} {Q : D ⥤ C}
    (s : L ⊣ R) (t : P ⊣ Q) {F : A ⥤ C} {G : B ⥤ D}
    (β : R ⋙ F ⟶ G ⋙ Q) (x : A) :
    ((mateEquiv s t).symm β).app x =
      P.map (F.map (s.unit.app x)) ≫ P.map (β.app (L.obj x)) ≫ t.counit.app (G.obj (L.obj x)) := by
  simp [mateEquiv_symm_apply]

section Vertices

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [HasShift C ℤ] [HasShift D ℤ]
  {L : A ⥤ B} {R : B ⥤ A} {P : C ⥤ D} {Q : D ⥤ C}
  [P.CommShift ℤ] [Q.CommShift ℤ]
  (s : L ⊣ R) (t : P ⊣ Q) [t.CommShift ℤ]
  {F : A ⥤ Triangle C} {G : B ⥤ Triangle D} (β : R ⋙ F ⟶ G ⋙ Q.mapTriangle)

/-- The first vertex of the inverse mate of a square of triangle functors. -/
theorem triangleMate_hom₁ (x : A) :
    (((mateEquiv s (mapTriangleAdjunction t)).symm β).app x).hom₁ =
      ((mateEquiv (G := F ⋙ Triangle.π₁) (H := G ⋙ Triangle.π₁) s t).symm
        (whiskerRight β Triangle.π₁)).app x := by
  have h := inverseMate_app s t (F := F ⋙ Triangle.π₁) (G := G ⋙ Triangle.π₁)
    (whiskerRight β Triangle.π₁) x
  refine Eq.trans ?_ h.symm
  simp [mateEquiv_symm_apply, Triangle.π₁]

/-- The second vertex of the inverse mate of a square of triangle functors. -/
theorem triangleMate_hom₂ (x : A) :
    (((mateEquiv s (mapTriangleAdjunction t)).symm β).app x).hom₂ =
      ((mateEquiv (G := F ⋙ Triangle.π₂) (H := G ⋙ Triangle.π₂) s t).symm
        (whiskerRight β Triangle.π₂)).app x := by
  have h := inverseMate_app s t (F := F ⋙ Triangle.π₂) (G := G ⋙ Triangle.π₂)
    (whiskerRight β Triangle.π₂) x
  refine Eq.trans ?_ h.symm
  simp [mateEquiv_symm_apply, Triangle.π₂]

/-- The third vertex of the inverse mate of a square of triangle functors. -/
theorem triangleMate_hom₃ (x : A) :
    (((mateEquiv s (mapTriangleAdjunction t)).symm β).app x).hom₃ =
      ((mateEquiv (G := F ⋙ Triangle.π₃) (H := G ⋙ Triangle.π₃) s t).symm
        (whiskerRight β Triangle.π₃)).app x := by
  have h := inverseMate_app s t (F := F ⋙ Triangle.π₃) (G := G ⋙ Triangle.π₃)
    (whiskerRight β Triangle.π₃) x
  refine Eq.trans ?_ h.symm
  simp [mateEquiv_symm_apply, Triangle.π₃]

end Vertices

section Identify

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  {L : A ⥤ B} {R : B ⥤ A} {P : C ⥤ D} {Q : D ⥤ C}
  (s : L ⊣ R) (t : P ⊣ Q) {F F' : A ⥤ C} {G G' : B ⥤ D}

/-- Change the vertex identifications of an inverse mate of the inverse of an isomorphism,
using the change of identifications of its forward isomorphism. -/
theorem inverseMate_app_of_identifications (e : F ≅ F') (d : G ≅ G')
    (β : G ⋙ Q ≅ R ⋙ F) (γ : G' ⋙ Q ≅ R ⋙ F')
    (h : ∀ y, Q.map (d.inv.app y) ≫ β.hom.app y ≫ e.hom.app (R.obj y) = γ.hom.app y)
    (x : A) :
    P.map (e.inv.app x) ≫ ((mateEquiv s t).symm β.inv).app x ≫ d.hom.app (L.obj x) =
      ((mateEquiv s t).symm γ.inv).app x := by
  have hh : isoWhiskerRight d.symm Q ≪≫ β ≪≫ isoWhiskerLeft R e = γ := by
    ext y
    exact h y
  have hβ : whiskerLeft R e.inv ≫ β.inv ≫ whiskerRight d.hom Q = γ.inv := by
    rw [← hh]
    simp [Category.assoc]
  have hm := mateEquiv_whiskerTop_whiskerBottom s t ((mateEquiv s t).symm β.inv) e.inv d.hom
  rw [Equiv.apply_symm_apply] at hm
  simp only [TwoSquare.whiskerTop, TwoSquare.whiskerBottom, TwoSquare.whiskerLeft,
    TwoSquare.whiskerRight, Category.assoc] at hm
  rw [hβ] at hm
  have hm' := ((mateEquiv s t).eq_symm_apply).2 hm
  exact NatTrans.congr_app hm' x

end Identify

section Pasting

open CategoryTheory.TwoSquare

variable {A₀ A₁ A₂ A₃ B₀ B₁ B₂ B₃ : Type*}
  [Category* A₀] [Category* A₁] [Category* A₂] [Category* A₃]
  [Category* B₀] [Category* B₁] [Category* B₂] [Category* B₃]
  {L₀ : A₀ ⥤ B₀} {L₁ : A₁ ⥤ B₁} {L₂ : A₂ ⥤ B₂} {L₃ : A₃ ⥤ B₃}
  {R₀ : B₀ ⥤ A₀} {R₁ : B₁ ⥤ A₁} {R₂ : B₂ ⥤ A₂} {R₃ : B₃ ⥤ A₃}
  (s₀ : L₀ ⊣ R₀) (s₁ : L₁ ⊣ R₁) (s₂ : L₂ ⊣ R₂) (s₃ : L₃ ⊣ R₃)
  {F₁ : A₀ ⥤ A₁} {F₂ : A₁ ⥤ A₂} {F₃ : A₂ ⥤ A₃}
  {G₁ : B₀ ⥤ B₁} {G₂ : B₁ ⥤ B₂} {G₃ : B₂ ⥤ B₃}

/-- The mate of the pasting along three successive functors, when the three mates are
inverses of isomorphisms. -/
theorem mateEquiv_paste_inv_three
    (p : F₁ ⋙ L₁ ⟶ L₀ ⋙ G₁) (q : F₂ ⋙ L₂ ⟶ L₁ ⋙ G₂) (r : F₃ ⋙ L₃ ⟶ L₂ ⋙ G₃)
    (P : G₁ ⋙ R₁ ≅ R₀ ⋙ F₁) (Q : G₂ ⋙ R₂ ≅ R₁ ⋙ F₂) (R : G₃ ⋙ R₃ ≅ R₂ ⋙ F₃)
    (hp : (mateEquiv s₀ s₁) p = P.inv) (hq : (mateEquiv s₁ s₂) q = Q.inv)
    (hr : (mateEquiv s₂ s₃) r = R.inv) :
    mateEquiv (G := (F₁ ⋙ F₂) ⋙ F₃) (H := (G₁ ⋙ G₂) ⋙ G₃) s₀ s₃
        (whiskerLeft (F₁ ⋙ F₂) r ≫ whiskerRight (whiskerLeft F₁ q ≫ whiskerRight p G₂) G₃) =
      (isoWhiskerLeft (G₁ ⋙ G₂) R ≪≫
        isoWhiskerRight (isoWhiskerLeft G₁ Q ≪≫ isoWhiskerRight P F₂) F₃).inv := by
  have h : whiskerLeft (F₁ ⋙ F₂) r ≫ whiskerRight (whiskerLeft F₁ q ≫ whiskerRight p G₂) G₃ =
      (p ≫ₕ q) ≫ₕ r := by
    ext x
    simp [TwoSquare.hComp, Category.assoc]
  rw [h, mateEquiv_vcomp s₀ s₂ s₃, mateEquiv_vcomp s₀ s₁ s₂, hp, hq, hr]
  ext y
  simp [TwoSquare.vComp, Category.assoc]

end Pasting

end Langlands.DerivedCone
