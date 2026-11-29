import Mathlib.CategoryTheory.Shift.CommShift
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.Algebra.Group.Int.Defs

/-!
# Transport of the bijectivity of a functor on a set of morphisms

For a functor `F : C ⥤ D` and objects `A`, `B` of `C`, consider the map
`F.map : (A ⟶ B) → (F.obj A ⟶ F.obj B)`. This file records how its bijectivity is transported:

* along isomorphisms `A ≅ A'`, `B ≅ B'` (`Langlands.CategoryTheory.bijective_map_iff_of_iso`);
* along a natural isomorphism `F ≅ G` (`Langlands.CategoryTheory.bijective_map_iff_of_natIso`);
* along a square of functors commuting up to a natural isomorphism `F ⋙ H' ≅ H ⋙ G`, when `H` and
  `H'` are bijective on the relevant sets of morphisms
  (`Langlands.CategoryTheory.bijective_map_iff_of_square`);
* along shifts, for a functor commuting with shifts
  (`Langlands.CategoryTheory.bijective_map_shift_iff`,
  `Langlands.CategoryTheory.bijective_map_shift_left_iff`).

It also records the transport of the bijectivity of a post-composition map `c ↦ c ≫ φ` along an
adjunction (`Langlands.CategoryTheory.bijective_comp_iff_of_adjunction`) and along the shift
(`Langlands.CategoryTheory.bijective_comp_shift_iff`), and identifies post-composition with a
morphism built from three adjunctions with a functor on a set of morphisms
(`Langlands.CategoryTheory.bijective_comp_homEquiv_iff`).
-/

namespace Langlands.CategoryTheory

open _root_.CategoryTheory

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} {D : Type u₂} {C' : Type u₃} {D' : Type u₄} [Category.{v₁} C]
  [Category.{v₂} D] [Category.{v₃} C'] [Category.{v₄} D']

/-- The bijectivity of `F.map` on `Hom(A, B)` depends on `A` and `B` only up to isomorphism. -/
lemma bijective_map_iff_of_iso (F : C ⥤ D) {A A' B B' : C} (eA : A ≅ A') (eB : B ≅ B') :
    Function.Bijective (F.map : (A ⟶ B) → (F.obj A ⟶ F.obj B)) ↔
      Function.Bijective (F.map : (A' ⟶ B') → (F.obj A' ⟶ F.obj B')) := by
  have key : (F.map : (A' ⟶ B') → (F.obj A' ⟶ F.obj B')) ∘ (Iso.homCongr eA eB) =
      (Iso.homCongr (F.mapIso eA) (F.mapIso eB)) ∘ (F.map : (A ⟶ B) → (F.obj A ⟶ F.obj B)) := by
    funext g
    simp [Iso.homCongr_apply]
  constructor
  · intro h
    have h' : Function.Bijective ((F.map : (A' ⟶ B') → (F.obj A' ⟶ F.obj B')) ∘
        (Iso.homCongr eA eB)) := by
      rw [key]
      exact (Iso.homCongr (F.mapIso eA) (F.mapIso eB)).bijective.comp h
    exact (Function.Bijective.of_comp_iff _ (Iso.homCongr eA eB).bijective).1 h'
  · intro h
    have h' : Function.Bijective ((Iso.homCongr (F.mapIso eA) (F.mapIso eB)) ∘
        (F.map : (A ⟶ B) → (F.obj A ⟶ F.obj B))) := by
      rw [← key]
      exact h.comp (Iso.homCongr eA eB).bijective
    exact (Function.Bijective.of_comp_iff' (Iso.homCongr (F.mapIso eA) (F.mapIso eB)).bijective
      _).1 h'

/-- The bijectivity of `F.map` on `Hom(A, B)` is invariant under natural isomorphisms of `F`. -/
lemma bijective_map_iff_of_natIso {F G : C ⥤ D} (e : F ≅ G) (A B : C) :
    Function.Bijective (F.map : (A ⟶ B) → (F.obj A ⟶ F.obj B)) ↔
      Function.Bijective (G.map : (A ⟶ B) → (G.obj A ⟶ G.obj B)) := by
  have key : (G.map : (A ⟶ B) → (G.obj A ⟶ G.obj B)) =
      (Iso.homCongr (e.app A) (e.app B)) ∘ (F.map : (A ⟶ B) → (F.obj A ⟶ F.obj B)) := by
    funext g
    simp [Iso.homCongr_apply]
  rw [key]
  exact (Function.Bijective.of_comp_iff' (Iso.homCongr (e.app A) (e.app B)).bijective _).symm

/-- **Transport along a square.** Let `F ⋙ H' ≅ H ⋙ G` and let `A`, `B` be objects of the source
of `F` such that `H` is bijective on `Hom(A, B)` and `H'` is bijective on `Hom(F A, F B)`. Then
`F` is bijective on `Hom(A, B)` if and only if `G` is bijective on `Hom(H A, H B)`. -/
lemma bijective_map_iff_of_square (F : C ⥤ D) (G : C' ⥤ D') (H : C ⥤ C') (H' : D ⥤ D')
    (e : F ⋙ H' ≅ H ⋙ G) {A B : C}
    (hH : Function.Bijective (H.map : (A ⟶ B) → (H.obj A ⟶ H.obj B)))
    (hH' : Function.Bijective (H'.map : (F.obj A ⟶ F.obj B) → _)) :
    Function.Bijective (F.map : (A ⟶ B) → (F.obj A ⟶ F.obj B)) ↔
      Function.Bijective (G.map : (H.obj A ⟶ H.obj B) → (G.obj (H.obj A) ⟶ G.obj (H.obj B))) := by
  have key : (H'.map : (F.obj A ⟶ F.obj B) → _) ∘ (F.map : (A ⟶ B) → (F.obj A ⟶ F.obj B)) =
      (Iso.homCongr (e.app A).symm (e.app B).symm) ∘
        (G.map : (H.obj A ⟶ H.obj B) → (G.obj (H.obj A) ⟶ G.obj (H.obj B))) ∘
          (H.map : (A ⟶ B) → (H.obj A ⟶ H.obj B)) := by
    funext g
    have := e.hom.naturality g
    simp only [Functor.comp_map] at this
    simp only [Function.comp_apply, Iso.homCongr_apply, Iso.symm_inv, Iso.symm_hom, Iso.app_hom,
      Iso.app_inv]
    rw [← reassoc_of% this, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  constructor
  · intro h
    have h₁ : Function.Bijective ((Iso.homCongr (e.app A).symm (e.app B).symm) ∘
        (G.map : (H.obj A ⟶ H.obj B) → (G.obj (H.obj A) ⟶ G.obj (H.obj B))) ∘
          (H.map : (A ⟶ B) → (H.obj A ⟶ H.obj B))) := by
      rw [← key]
      exact hH'.comp h
    have h₂ := (Function.Bijective.of_comp_iff' (Iso.homCongr (e.app A).symm
      (e.app B).symm).bijective _).1 h₁
    exact (Function.Bijective.of_comp_iff _ hH).1 h₂
  · intro h
    have h₁ : Function.Bijective ((H'.map : (F.obj A ⟶ F.obj B) → _) ∘
        (F.map : (A ⟶ B) → (F.obj A ⟶ F.obj B))) := by
      rw [key]
      exact (Iso.homCongr (e.app A).symm (e.app B).symm).bijective.comp (h.comp hH)
    exact (Function.Bijective.of_comp_iff' hH' _).1 h₁

/-- A functor commuting with the shift by `n` is bijective on `Hom(A⟦n⟧, B⟦n⟧)` if and only if
it is bijective on `Hom(A, B)`. -/
lemma bijective_map_shift_iff {A : Type*} [AddGroup A] [HasShift C A] [HasShift D A]
    (F : C ⥤ D) [F.CommShift A] (X Y : C) (n : A) :
    Function.Bijective (F.map : (X⟦n⟧ ⟶ Y⟦n⟧) → (F.obj (X⟦n⟧) ⟶ F.obj (Y⟦n⟧))) ↔
      Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) := by
  refine (bijective_map_iff_of_square F F (shiftFunctor C n) (shiftFunctor D n)
    (F.commShiftIso n).symm ?_ ?_).symm
  · exact (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C n)).map_bijective X Y
  · exact (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor D n)).map_bijective _ _

/-- A functor commuting with the shifts by `n` and `-n` is bijective on `Hom(X⟦n⟧, Y)` if and
only if it is bijective on `Hom(X, Y⟦-n⟧)`. -/
lemma bijective_map_shift_left_iff [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D) [F.CommShift ℤ]
    (X Y : C) (n : ℤ) :
    Function.Bijective (F.map : (X⟦n⟧ ⟶ Y) → (F.obj (X⟦n⟧) ⟶ F.obj Y)) ↔
      Function.Bijective (F.map : (X ⟶ Y⟦-n⟧) → (F.obj X ⟶ F.obj (Y⟦-n⟧))) := by
  rw [bijective_map_iff_of_iso F (Iso.refl (X⟦n⟧)) ((shiftFunctorCompIsoId C (-n) n
    (neg_add_cancel n)).symm.app Y)]
  exact bijective_map_shift_iff F X (Y⟦-n⟧) n

/-- For an adjunction `L ⊣ R`, post-composition with `φ : W₁ ⟶ W₂` is bijective on `Hom(L X, W₁)`
if and only if post-composition with `R φ` is bijective on `Hom(X, R W₁)`. -/
lemma bijective_comp_iff_of_adjunction {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (X : C)
    {W₁ W₂ : D} (φ : W₁ ⟶ W₂) :
    Function.Bijective (fun c : L.obj X ⟶ W₁ ↦ c ≫ φ) ↔
      Function.Bijective (fun c : X ⟶ R.obj W₁ ↦ c ≫ R.map φ) := by
  have key : (fun c : X ⟶ R.obj W₁ ↦ c ≫ R.map φ) ∘ (adj.homEquiv X W₁) =
      (adj.homEquiv X W₂) ∘ (fun c : L.obj X ⟶ W₁ ↦ c ≫ φ) := by
    funext c
    simp [Adjunction.homEquiv_naturality_right]
  rw [← Function.Bijective.of_comp_iff' (adj.homEquiv X W₂).bijective, ← key,
    Function.Bijective.of_comp_iff _ (adj.homEquiv X W₁).bijective]

/-- Post-composition with `φ⟦n⟧` is bijective on `Hom(X, W₁⟦n⟧)` if and only if post-composition
with `φ` is bijective on `Hom(X⟦-n⟧, W₁)`. -/
lemma bijective_comp_shift_iff [HasShift C ℤ] (X : C) {W₁ W₂ : C}
    (φ : W₁ ⟶ W₂) (n : ℤ) :
    Function.Bijective (fun c : X ⟶ W₁⟦n⟧ ↦ c ≫ φ⟦n⟧') ↔
      Function.Bijective (fun c : X⟦-n⟧ ⟶ W₁ ↦ c ≫ φ) :=
  (bijective_comp_iff_of_adjunction (shiftEquiv' C (-n) n (neg_add_cancel n)).toAdjunction
    X φ).symm

/-- **Post-composition with a germ morphism.** Let `L_U ⊣ R_U`, `L_a ⊣ R_a` and `L_F ⊣ R_F` be
adjunctions, and let `L_Z`, `L_s` be functors with `α : L_U ≅ L_Z ⋙ L_a` and
`β : L_F ≅ L_Z ⋙ L_s`. For an object `K` of the source of `R_U`, let
`h : L_Z (R_U K) ⟶ R_a K` be adjoint to `α⁻¹ ≫ ε_K : L_a (L_Z (R_U K)) ⟶ K` and let
`φ : R_U K ⟶ R_F (L_s (R_a K))` be adjoint to `β ≫ L_s h`. Then, for every object `Q`,
post-composition with `φ` is bijective on `Hom(Q, R_U K)` if and only if `L_s` is bijective on
`Hom(L_Z Q, R_a K)`. -/
lemma bijective_comp_homEquiv_iff {𝒵 𝒰 𝒮 ℱ : Type*} [Category 𝒵] [Category 𝒰] [Category 𝒮]
    [Category ℱ] {LU : 𝒵 ⥤ 𝒰} {RU : 𝒰 ⥤ 𝒵} (adjU : LU ⊣ RU) {La : 𝒮 ⥤ 𝒰} {Ra : 𝒰 ⥤ 𝒮}
    (adja : La ⊣ Ra) {LF : 𝒵 ⥤ ℱ} {RF : ℱ ⥤ 𝒵} (adjF : LF ⊣ RF) (LZ : 𝒵 ⥤ 𝒮) (Ls : 𝒮 ⥤ ℱ)
    (α : LU ≅ LZ ⋙ La) (β : LF ≅ LZ ⋙ Ls) (K : 𝒰) (Q : 𝒵) :
    Function.Bijective (fun c : Q ⟶ RU.obj K ↦ c ≫ adjF.homEquiv _ _
        (β.hom.app (RU.obj K) ≫
          Ls.map (adja.homEquiv _ _ (α.inv.app (RU.obj K) ≫ adjU.counit.app K)))) ↔
      Function.Bijective (Ls.map : (LZ.obj Q ⟶ Ra.obj K) → (Ls.obj (LZ.obj Q) ⟶ Ls.obj (Ra.obj K))) := by
  let h := adja.homEquiv _ _ (α.inv.app (RU.obj K) ≫ adjU.counit.app K)
  -- `c ↦ L_Z c ≫ h` is the bijection `Hom(Q, R_U K) ≃ Hom(L_Z Q, R_a K)`.
  let Ψ : (Q ⟶ RU.obj K) ≃ (LZ.obj Q ⟶ Ra.obj K) :=
    (adjU.homEquiv Q K).symm.trans (((α.app Q).homCongr (Iso.refl K)).trans
      (adja.homEquiv (LZ.obj Q) K))
  have hΨ : ∀ c, Ψ c = LZ.map c ≫ h := by
    intro c
    have := α.inv.naturality c
    simp only [Functor.comp_map] at this
    simp only [Ψ, h, Equiv.trans_apply, Iso.homCongr_apply, Iso.app_inv, Iso.refl_hom,
      Category.comp_id, Adjunction.homEquiv_counit]
    rw [← reassoc_of% this, Adjunction.homEquiv_naturality_left]
    rfl
  let χ : (Ls.obj (LZ.obj Q) ⟶ Ls.obj (Ra.obj K)) ≃ (Q ⟶ RF.obj (Ls.obj (Ra.obj K))) :=
    ((β.app Q).homCongr (Iso.refl _)).symm.trans (adjF.homEquiv _ _)
  have key : (fun c : Q ⟶ RU.obj K ↦ c ≫ adjF.homEquiv _ _ (β.hom.app (RU.obj K) ≫ Ls.map h)) =
      χ ∘ (Ls.map : (LZ.obj Q ⟶ Ra.obj K) → _) ∘ Ψ := by
    funext c
    have := β.hom.naturality c
    simp only [Functor.comp_map] at this
    simp only [Function.comp_apply, χ, hΨ, Equiv.trans_apply, Iso.homCongr_symm,
      Iso.homCongr_apply, Iso.symm_inv, Iso.app_hom, Iso.refl_symm, Iso.refl_hom,
      Category.comp_id, Functor.map_comp]
    rw [← Adjunction.homEquiv_naturality_left, reassoc_of% this]
    rfl
  change Function.Bijective
    (fun c : Q ⟶ RU.obj K ↦ c ≫ adjF.homEquiv _ _ (β.hom.app (RU.obj K) ≫ Ls.map h)) ↔ _
  rw [key, Function.Bijective.of_comp_iff' χ.bijective,
    Function.Bijective.of_comp_iff _ Ψ.bijective]

end Langlands.CategoryTheory
