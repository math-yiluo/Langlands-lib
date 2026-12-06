import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Adjunction.Mates
import WeilConjectures.CategoryTheory.ModuleObjects.ChangeOfScalarsSquare

/-!
# Tensor comparisons and the mates of restriction exchanges
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal Functor.LaxMonoidal

namespace Langlands.DerivedTensorCone

section Doctrinal

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] [MonoidalCategory 𝒞]
  {𝒟 : Type u₂} [Category.{v₂} 𝒟] [MonoidalCategory 𝒟]
  {F : 𝒞 ⥤ 𝒟} {G : 𝒟 ⥤ 𝒞} (adj : F ⊣ G) [F.OplaxMonoidal] [G.LaxMonoidal]

/-- If the tensorator of the right adjoint `G` is the transpose of the cotensorator of the left
adjoint `F` composed with counits, then the tensor product of the transposes of `f` and `g`,
followed by the tensorator of `G`, is the transpose of the cotensorator of `F` followed by
`f ⊗ g`. -/
theorem unit_comp_map_tensorHom_μ
    (hμ : ∀ X Y : 𝒟, μ G X Y =
      adj.homEquiv _ _ (δ F (G.obj X) (G.obj Y) ≫ (adj.counit.app X ⊗ₘ adj.counit.app Y)))
    {A B : 𝒞} {X Y : 𝒟} (f : F.obj A ⟶ X) (g : F.obj B ⟶ Y) :
    ((adj.unit.app A ≫ G.map f) ⊗ₘ (adj.unit.app B ≫ G.map g)) ≫ μ G X Y =
      adj.unit.app (A ⊗ B) ≫ G.map (δ F A B ≫ (f ⊗ₘ g)) := by
  rw [hμ, Adjunction.homEquiv_unit, ← adj.unit_naturality_assoc, ← G.map_comp,
    ← δ_natural_assoc, tensorHom_comp_tensorHom]
  congr 3
  simp

end Doctrinal

section Transfer

variable {𝒯 : Type u₁} [Category.{v₁} 𝒯] [MonoidalCategory 𝒯]
  {𝒯' : Type u₂} [Category.{v₂} 𝒯'] [MonoidalCategory 𝒯']
  {𝒮 : Type u₃} [Category.{v₃} 𝒮] [MonoidalCategory 𝒮]
  {𝒮' : Type u₄} [Category.{v₄} 𝒮'] [MonoidalCategory 𝒮']
  {TT : 𝒯 ⥤ 𝒯'} {RT : 𝒯' ⥤ 𝒯} (adjT : TT ⊣ RT)
  {TS : 𝒮 ⥤ 𝒮'} {RS : 𝒮' ⥤ 𝒮} (adjS : TS ⊣ RS)
  [TT.OplaxMonoidal] [TS.OplaxMonoidal] [RT.LaxMonoidal] [RS.LaxMonoidal]
  {Φ Λ : 𝒯 ⥤ 𝒮} {Φ' Λ' : 𝒯' ⥤ 𝒮'}
  (ρ : Φ' ⋙ RS ≅ RT ⋙ Φ) (ρI : Λ' ⋙ RS ≅ RT ⋙ Λ)

/-- **Transfer of tensor compatibility from restriction to extension.** Let `T ⊣ R` be adjunctions
on two levels (for instance extension and restriction of scalars), with oplax monoidal left
adjoints and right adjoints whose tensorators are the transposes of the cotensorators. Let
`ρ : Φ' ⋙ R ≅ R ⋙ Φ` and `ρI : Λ' ⋙ R ≅ R ⋙ Λ` be exchange isomorphisms and let
`d : Φ K ⊗ Λ W ⟶ Φ (K ⊗ W)`, `d'` be families of maps, `d` natural in both variables. If the
restriction exchanges are compatible with `d`, `d'` and the tensorators of the right adjoints,
then their mates `Adjunction.pushHomOfComapIso` are compatible with `d`, `d'` and the
cotensorators of the left adjoints:
`T(d K W) ≫ ex (K ⊗ W) ≫ Φ'(δ K W) = δ (Φ K) (Λ W) ≫ (ex K ⊗ exI W) ≫ d' (T K) (T W)`. -/
theorem pushHomOfComapIso_tensor_comparison
    (hμT : ∀ X Y : 𝒯', μ RT X Y =
      adjT.homEquiv _ _ (δ TT (RT.obj X) (RT.obj Y) ≫ (adjT.counit.app X ⊗ₘ adjT.counit.app Y)))
    (hμS : ∀ X Y : 𝒮', μ RS X Y =
      adjS.homEquiv _ _ (δ TS (RS.obj X) (RS.obj Y) ≫ (adjS.counit.app X ⊗ₘ adjS.counit.app Y)))
    (d : ∀ K W : 𝒯, Φ.obj K ⊗ Λ.obj W ⟶ Φ.obj (K ⊗ W))
    (d' : ∀ X Y : 𝒯', Φ'.obj X ⊗ Λ'.obj Y ⟶ Φ'.obj (X ⊗ Y))
    (hd : ∀ {K K' W W' : 𝒯} (f : K ⟶ K') (g : W ⟶ W'),
      (Φ.map f ⊗ₘ Λ.map g) ≫ d K' W' = d K W ≫ Φ.map (f ⊗ₘ g))
    (hB : ∀ X Y : 𝒯',
      μ RS (Φ'.obj X) (Λ'.obj Y) ≫ RS.map (d' X Y) ≫ ρ.hom.app (X ⊗ Y) =
        (ρ.hom.app X ⊗ₘ ρI.hom.app Y) ≫ d (RT.obj X) (RT.obj Y) ≫ Φ.map (μ RT X Y))
    (K W : 𝒯) :
    TS.map (d K W) ≫ (Adjunction.pushHomOfComapIso adjT adjS ρ).app (K ⊗ W) ≫
        Φ'.map (δ TT K W) =
      δ TS (Φ.obj K) (Λ.obj W) ≫
        ((Adjunction.pushHomOfComapIso adjT adjS ρ).app K ⊗ₘ
          (Adjunction.pushHomOfComapIso adjT adjS ρI).app W) ≫
        d' (TT.obj K) (TT.obj W) := by
  set ex := Adjunction.pushHomOfComapIso adjT adjS ρ with hex_def
  set exI := Adjunction.pushHomOfComapIso adjT adjS ρI with hexI_def
  have hex : ∀ M : 𝒯, adjS.unit.app (Φ.obj M) ≫ RS.map (ex.app M) =
      Φ.map (adjT.unit.app M) ≫ ρ.inv.app (TT.obj M) := fun M =>
    (unit_mateEquiv_symm adjT adjS (TwoSquare.mk _ _ _ _ ρ.inv) M).symm
  have hexI : ∀ M : 𝒯, adjS.unit.app (Λ.obj M) ≫ RS.map (exI.app M) =
      Λ.map (adjT.unit.app M) ≫ ρI.inv.app (TT.obj M) := fun M =>
    (unit_mateEquiv_symm adjT adjS (TwoSquare.mk _ _ _ _ ρI.inv) M).symm
  have hT : (adjT.unit.app K ⊗ₘ adjT.unit.app W) ≫ μ RT (TT.obj K) (TT.obj W) =
      adjT.unit.app (K ⊗ W) ≫ RT.map (δ TT K W) := by
    have h := unit_comp_map_tensorHom_μ adjT hμT (𝟙 (TT.obj K)) (𝟙 (TT.obj W))
    have e₁ : adjT.unit.app K ≫ RT.map (𝟙 (TT.obj K)) = adjT.unit.app K := by
      rw [CategoryTheory.Functor.map_id]; exact Category.comp_id _
    have e₂ : adjT.unit.app W ≫ RT.map (𝟙 (TT.obj W)) = adjT.unit.app W := by
      rw [CategoryTheory.Functor.map_id]; exact Category.comp_id _
    rw [e₁, e₂, MonoidalCategory.id_tensorHom_id] at h
    exact h.trans (congrArg (adjT.unit.app (K ⊗ W) ≫ ·)
      (congrArg RT.map (Category.comp_id _)))
  have hS := unit_comp_map_tensorHom_μ adjS hμS (ex.app K) (exI.app W)
  rw [hex, hexI] at hS
  have hB' : μ RS (Φ'.obj (TT.obj K)) (Λ'.obj (TT.obj W)) ≫ RS.map (d' (TT.obj K) (TT.obj W)) =
      (ρ.hom.app (TT.obj K) ⊗ₘ ρI.hom.app (TT.obj W)) ≫ d (RT.obj (TT.obj K)) (RT.obj (TT.obj W)) ≫
        Φ.map (μ RT (TT.obj K) (TT.obj W)) ≫ ρ.inv.app (TT.obj K ⊗ TT.obj W) := by
    have h : (μ RS (Φ'.obj (TT.obj K)) (Λ'.obj (TT.obj W)) ≫ RS.map (d' (TT.obj K) (TT.obj W))) ≫
        ρ.hom.app (TT.obj K ⊗ TT.obj W) =
        (ρ.hom.app (TT.obj K) ⊗ₘ ρI.hom.app (TT.obj W)) ≫ d (RT.obj (TT.obj K)) (RT.obj (TT.obj W)) ≫
          Φ.map (μ RT (TT.obj K) (TT.obj W)) := by
      rw [Category.assoc]; exact hB (TT.obj K) (TT.obj W)
    have h₂ := (Iso.eq_comp_inv (ρ.app (TT.obj K ⊗ TT.obj W))).mpr h
    simpa only [Category.assoc, Iso.app_inv] using h₂
  have hn : ρ.inv.app (TT.obj (K ⊗ W)) ≫ RS.map (Φ'.map (δ TT K W)) =
      Φ.map (RT.map (δ TT K W)) ≫ ρ.inv.app (TT.obj K ⊗ TT.obj W) :=
    (ρ.inv.naturality (δ TT K W)).symm
  apply (adjS.homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit]
  calc adjS.unit.app (Φ.obj K ⊗ Λ.obj W) ≫
        RS.map (TS.map (d K W) ≫ ex.app (K ⊗ W) ≫ Φ'.map (δ TT K W))
      = d K W ≫ (adjS.unit.app (Φ.obj (K ⊗ W)) ≫ RS.map (ex.app (K ⊗ W))) ≫
          RS.map (Φ'.map (δ TT K W)) := by
        rw [Functor.map_comp, Functor.map_comp, Category.assoc (adjS.unit.app _)]
        exact adjS.unit_naturality_assoc (d K W) _
    _ = d K W ≫ Φ.map (adjT.unit.app K ⊗ₘ adjT.unit.app W) ≫
          Φ.map (μ RT (TT.obj K) (TT.obj W)) ≫ ρ.inv.app (TT.obj K ⊗ TT.obj W) := by
        rw [hex, Category.assoc, hn, ← Φ.map_comp_assoc, ← Φ.map_comp_assoc, hT]
    _ = (Φ.map (adjT.unit.app K) ⊗ₘ Λ.map (adjT.unit.app W)) ≫
          d (RT.obj (TT.obj K)) (RT.obj (TT.obj W)) ≫
          Φ.map (μ RT (TT.obj K) (TT.obj W)) ≫ ρ.inv.app (TT.obj K ⊗ TT.obj W) := by
        rw [reassoc_of% (hd (adjT.unit.app K) (adjT.unit.app W))]
    _ = ((Φ.map (adjT.unit.app K) ≫ ρ.inv.app (TT.obj K)) ⊗ₘ
          (Λ.map (adjT.unit.app W) ≫ ρI.inv.app (TT.obj W))) ≫
          μ RS (Φ'.obj (TT.obj K)) (Λ'.obj (TT.obj W)) ≫ RS.map (d' (TT.obj K) (TT.obj W)) := by
        have c₁ : (Φ.map (adjT.unit.app K) ≫ ρ.inv.app (TT.obj K)) ≫ ρ.hom.app (TT.obj K) =
            Φ.map (adjT.unit.app K) := by
          rw [Category.assoc, Iso.inv_hom_id_app]; exact Category.comp_id _
        have c₂ : (Λ.map (adjT.unit.app W) ≫ ρI.inv.app (TT.obj W)) ≫ ρI.hom.app (TT.obj W) =
            Λ.map (adjT.unit.app W) := by
          rw [Category.assoc, Iso.inv_hom_id_app]; exact Category.comp_id _
        rw [hB', tensorHom_comp_tensorHom_assoc, c₁, c₂]
    _ = adjS.unit.app (Φ.obj K ⊗ Λ.obj W) ≫
          RS.map (δ TS (Φ.obj K) (Λ.obj W) ≫ (ex.app K ⊗ₘ exI.app W) ≫
            d' (TT.obj K) (TT.obj W)) := by
        rw [reassoc_of% hS, ← Category.assoc (δ TS _ _), Functor.map_comp RS _ (d' _ _)]

end Transfer

end Langlands.DerivedTensorCone
