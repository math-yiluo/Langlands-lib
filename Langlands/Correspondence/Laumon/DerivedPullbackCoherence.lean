import Langlands.Correspondence.Laumon.NearbyCycles

/-!
# Coherence of derived pullbacks of an input along commutative squares

Identities between the composition isomorphisms `leftDerivedUpperStarComp`,
`leftDerivedUpperStarCompOfEq` and the square comparisons `pullbackSquareComparison` of
derived pullbacks of condensed module complexes, together with transport lemmas for
equations of composites along equalities of objects and heterogeneous equalities of
morphisms.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

set_option maxHeartbeats 80000

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

section Transport

/-- Transport of an equation `x ≫ y = p ≫ q ≫ r` along equalities of its objects and
heterogeneous equalities of its morphisms. -/
theorem comp_eq_comp_comp_of_heq {C : Type*} [Category C] {a b c d e : C} {x : a ⟶ b}
    {y : b ⟶ e} {p : a ⟶ c} {q : c ⟶ d} {r : d ⟶ e} (H : x ≫ y = p ≫ q ≫ r)
    {a' b' c' d' e' : C} {x' : a' ⟶ b'} {y' : b' ⟶ e'} {p' : a' ⟶ c'} {q' : c' ⟶ d'}
    {r' : d' ⟶ e'} (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') (he : e = e')
    (hx : HEq x x') (hy : HEq y y') (hp : HEq p p') (hq : HEq q q') (hr : HEq r r') :
    x' ≫ y' = p' ≫ q' ≫ r' := by
  subst ha hb hc hd he
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hy
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hq
  obtain rfl := eq_of_heq hr
  exact H

/-- Transport of an equation `x ≫ y ≫ w = p ≫ q ≫ r` along equalities of its objects and
heterogeneous equalities of its morphisms. -/
theorem comp_comp_eq_comp_comp_of_heq {C : Type*} [Category C] {a b c d e z : C} {x : a ⟶ b}
    {y : b ⟶ c} {w : c ⟶ z} {p : a ⟶ d} {q : d ⟶ e} {r : e ⟶ z} (H : x ≫ y ≫ w = p ≫ q ≫ r)
    {a' b' c' d' e' z' : C} {x' : a' ⟶ b'} {y' : b' ⟶ c'} {w' : c' ⟶ z'} {p' : a' ⟶ d'}
    {q' : d' ⟶ e'} {r' : e' ⟶ z'} (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    (he : e = e') (hz : z = z') (hx : HEq x x') (hy : HEq y y') (hw : HEq w w') (hp : HEq p p')
    (hq : HEq q q') (hr : HEq r r') :
    x' ≫ y' ≫ w' = p' ≫ q' ≫ r' := by
  subst ha hb hc hd he hz
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hy
  obtain rfl := eq_of_heq hw
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hq
  obtain rfl := eq_of_heq hr
  exact H

/-- Images under a functor of equal morphisms are heterogeneously equal. -/
theorem functor_map_heq_of_eq {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {X Y : C}
    {x y : X ⟶ Y} (h : x = y) : HEq (F.map x) (F.map y) := by
  subst h
  rfl

/-- Components of a natural transformation at equal objects are heterogeneously equal. -/
theorem natTrans_app_heq_of_eq {C D : Type*} [Category C] [Category D] {F G : C ⥤ D}
    (α : F ⟶ G) {X Y : C} (h : X = Y) : HEq (α.app X) (α.app Y) := by
  subst h
  rfl

/-- Images under a functor of components of a natural transformation at equal objects are
heterogeneously equal. -/
theorem functor_map_app_heq_of_eq {C D E : Type*} [Category C] [Category D] [Category E]
    {F G : C ⥤ D} (H : D ⥤ E) (α : F ⟶ G) {X Y : C} (h : X = Y) :
    HEq (H.map (α.app X)) (H.map (α.app Y)) := by
  subst h
  rfl

end Transport

section Chase

/-- The chase reducing the left side of `compOfEq_inputComparison` to a composition
isomorphism. -/
private lemma chase_left {C : Type*} [Category C] {x₀ x₁ x₂ x₃ x₄ y₀ y₁ z₀ z₁ w₀ : C}
    (E : x₀ ⟶ x₁) (A : x₁ ⟶ x₂) (B : x₂ ⟶ x₃) (Ci : x₃ ⟶ x₄) (Ch : x₄ ⟶ x₃)
    (hC : Ch ≫ Ci = 𝟙 _) (U : y₀ ⟶ y₁) (V : y₁ ⟶ x₂) (U' : z₀ ⟶ z₁) (V' : z₁ ⟶ x₃)
    (Z : w₀ ⟶ x₄) (e₁ : x₀ = y₀) (e₂ : y₀ = z₀) (e₃ : w₀ = z₀)
    (F₁ : E ≫ A = eqToHom e₁ ≫ U ≫ V) (F₂ : U ≫ V ≫ B = eqToHom e₂ ≫ U' ≫ V')
    (F₃ : Z ≫ Ch = eqToHom e₃ ≫ U' ≫ V') :
    E ≫ A ≫ B ≫ Ci = eqToHom (e₁.trans (e₂.trans e₃.symm)) ≫ Z := by
  subst e₁ e₂ e₃
  simp only [eqToHom_refl, Category.id_comp] at F₁ F₂ F₃ ⊢
  rw [reassoc_of% F₁, reassoc_of% F₂, ← reassoc_of% F₃, hC, Category.comp_id]

/-- The chase reducing the right side of `compOfEq_inputComparison` to a composition
isomorphism. -/
private lemma chase_right {C : Type*} [Category C] {x₀ x₁ v₀ x₅ x₆ x₃ u₀ u₁ w₀ : C}
    (E : x₀ ⟶ x₁) (A : x₁ ⟶ x₅) (B : x₅ ⟶ x₆) (D : x₆ ⟶ x₃)
    (A' : v₀ ⟶ x₅) (E' : u₀ ⟶ v₀) (U : u₁ ⟶ x₆) (Ui : x₆ ⟶ u₁) (V : x₆ ⟶ x₅)
    (Z : w₀ ⟶ x₃) (e₄ : x₁ = v₀) (e₅ : x₀ = u₀) (e₆ : u₀ = u₁) (e₇ : u₁ = w₀)
    (R₁ : A = eqToHom e₄ ≫ A') (R₂ : E ≫ eqToHom e₄ = eqToHom e₅ ≫ E')
    (R₃ : E' ≫ A' = eqToHom e₆ ≫ U ≫ V) (R₄ : V ≫ B = 𝟙 _)
    (R₅ : D = Ui ≫ eqToHom e₇ ≫ Z) (R₆ : U ≫ Ui = 𝟙 _) :
    E ≫ A ≫ B ≫ D = eqToHom (e₅.trans (e₆.trans e₇)) ≫ Z := by
  subst R₁ R₅ e₅ e₆ e₇
  simp only [eqToHom_refl, Category.id_comp, Category.assoc] at R₂ R₃ ⊢
  simp only [reassoc_of% R₂, reassoc_of% R₃, reassoc_of% R₄, reassoc_of% R₆]

/-- The chase behind `pullbackSquareComparison_hom_app_comp_compOfEq_inv`. -/
private lemma inv_chase {C : Type*} [Category C] {a x z y : C} (A : a ⟶ x) (Bh : z ⟶ y)
    (H : x ⟶ y) (Hi : y ⟶ x) (hHi : H ≫ Hi = 𝟙 _) (e : x = z) (P : a ⟶ y)
    (hP : P = A ≫ eqToHom e ≫ Bh) (hH : H = eqToHom e ≫ Bh) : P ≫ Hi = A := by
  subst hP hH
  simp only [Category.assoc] at hHi ⊢
  rw [hHi, Category.comp_id]

end Chase

section Composition

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X₀ X Y : Scheme.{u}}

/-- `leftDerivedUpperStarCompOfEq` is the composition isomorphism up to `eqToHom`. -/
theorem leftDerivedUpperStarCompOfEq_hom_app_eqToHom {p : X₀ ⟶ X} {r : X ⟶ Y} {pr : X₀ ⟶ Y}
    (h : p ≫ r = pr)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj Λ Y))) :
    (leftDerivedUpperStarCompOfEq Λ h).hom.app K =
      eqToHom (by rw [h]) ≫ (leftDerivedUpperStarComp Λ p r).hom.app K := by
  subst h
  simp only [eqToHom_refl, Category.id_comp]
  rfl

/-- The pullback comparison of a square `g' ≫ p = p' ≫ g`, followed by the inverse of the
composition isomorphism `L(p' ≫ g)^* ≅ Lp^* ⋙ Lg'^*` along the square, is the inverse of the
composition isomorphism `L(p' ≫ g)^* ≅ Lg^* ⋙ Lp'^*`. -/
theorem pullbackSquareComparison_hom_app_comp_compOfEq_inv {X' Y' : Scheme.{u}}
    {p : X ⟶ Y} {g : Y' ⟶ Y} {p' : X' ⟶ Y'} {g' : X' ⟶ X}
    (sq : CommSq g' p' p g) (h : g' ≫ p = p' ≫ g)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj Λ Y))) :
    (pullbackSquareComparison Λ sq).hom.app K ≫ (leftDerivedUpperStarCompOfEq Λ h).inv.app K =
      (leftDerivedUpperStarComp Λ p' g).inv.app K := by
  exact inv_chase _ _ _ _ (Iso.hom_inv_id_app _ _) _ _ (pullbackSquareComparison_hom_app Λ sq K)
    (leftDerivedUpperStarCompOfEq_hom_app_eqToHom Λ h K)

end Composition

section Input

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {T₁ T₀ T₁' T₀' X₁ X : Scheme.{u}}

/-- The identification `Lc^* Lproj₀^* ≅ Lproj₁^* Lq^*` of the pullbacks of an input along
the two sides of a square `c ≫ proj₀ = proj₁ ≫ q` is compatible with maps `g₁`, `g₀` of the
two sources that commute with `c` (along `c'`) and are compatible with the projections. -/
theorem compOfEq_inputComparison {g₁ : T₁' ⟶ T₁} {c : T₁ ⟶ T₀} {g₀ : T₀' ⟶ T₀}
    {c' : T₁' ⟶ T₀'} {proj₁ : T₁ ⟶ X₁} {proj₁' : T₁' ⟶ X₁} {proj₀ : T₀ ⟶ X}
    {proj₀' : T₀' ⟶ X} {q : X₁ ⟶ X} (w : CommSq proj₁ c q proj₀) (w' : CommSq proj₁' c' q proj₀')
    (h : c' ≫ g₀ = g₁ ≫ c) (π₁ : g₁ ≫ proj₁ = proj₁') (π₀ : g₀ ≫ proj₀ = proj₀')
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    (leftDerivedUpperStarComp Λ g₁ c).hom.app (L((proj₀)^*⟦Λ⟧).obj B) ≫
        L((g₁)^*⟦Λ⟧).map ((pullbackSquareComparison Λ w).hom.app B) ≫
        (leftDerivedUpperStarCompOfEq Λ π₁).inv.app (L((q)^*⟦Λ⟧).obj B) =
      (leftDerivedUpperStarCompOfEq Λ h).hom.app (L((proj₀)^*⟦Λ⟧).obj B) ≫
        L((c')^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ π₀).inv.app B) ≫
        (pullbackSquareComparison Λ w').hom.app B := by
  subst π₁ π₀
  rw [← cancel_epi ((leftDerivedUpperStarComp Λ (g₁ ≫ c) proj₀).hom.app B)]
  refine (chase_left _ _ _ _ ((leftDerivedUpperStarComp Λ g₁ proj₁).hom.app _)
    (Iso.hom_inv_id_app _ _) _ _ _ _ ((leftDerivedUpperStarComp Λ (g₁ ≫ proj₁) q).hom.app B)
    _ _ _ (leftDerivedUpperStarComp_assoc_app Λ g₁ c proj₀ B)
    (map_pullbackSquareComparison_hom_app Λ w g₁ B)
    (leftDerivedUpperStarComp_assoc_app Λ g₁ proj₁ q B)).trans ?_
  refine (chase_right _ _ _ _ _ _ _ ((leftDerivedUpperStarComp Λ c' (g₀ ≫ proj₀)).inv.app B)
    _ _ _ _ _ _ (leftDerivedUpperStarCompOfEq_hom_app_eqToHom Λ h _)
    (leftDerivedUpperStarComp_hom_app_eqToHom Λ h.symm proj₀ B)
    (leftDerivedUpperStarComp_assoc_app Λ c' g₀ proj₀ B) ?_
    (pullbackSquareComparison_hom_app Λ w' B) (Iso.hom_inv_id_app _ _)).symm
  rw [← Functor.map_comp]
  exact (congrArg _ (Iso.hom_inv_id_app (leftDerivedUpperStarComp Λ g₀ proj₀) B)).trans
    (CategoryTheory.Functor.map_id _ _)

end Input

end Langlands.Henniart.Laumon
