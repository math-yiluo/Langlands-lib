import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic

/-!
# Transfer of bijectivity of maps induced on `Ext` groups along commuting exact functors
-/

noncomputable section

universe w₁ w₂ w₃ w₄

open CategoryTheory Limits Abelian

set_option autoImplicit false

namespace Langlands.CategoryTheory.ExtMapTransfer

variable {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  [Abelian A] [Abelian A'] [Abelian B] [Abelian B']
  [HasExt.{w₁} A] [HasExt.{w₂} A'] [HasExt.{w₃} B] [HasExt.{w₄} B']

/-- Post-composition with the class of an isomorphism is bijective on `Ext`: it is the map of
the additive equivalence `Ext.postcompAddEquiv`. -/
theorem bijective_comp_mk₀ {C : Type*} [Category* C] [Abelian C] [HasExt.{w₁} C]
    {Y Z : C} (f : Y ⟶ Z) [IsIso f] (X : C) (n : ℕ) :
    Function.Bijective (fun x : Ext X Y n => x.comp (Ext.mk₀ f) (add_zero n)) :=
  (Ext.postcompAddEquiv X (asIso f) n).bijective

/-- Pre-composition with the class of an isomorphism is bijective on `Ext`: it is the map of
the additive equivalence `Ext.precompAddEquiv`. -/
theorem bijective_mk₀_comp {C : Type*} [Category* C] [Abelian C] [HasExt.{w₁} C]
    {X X' : C} (f : X' ⟶ X) [IsIso f] (Y : C) (n : ℕ) :
    Function.Bijective (fun x : Ext X Y n => (Ext.mk₀ f).comp x (zero_add n)) :=
  (Ext.precompAddEquiv (asIso f) Y n).bijective

section Iso

variable (H : A ⥤ A') [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- Bijectivity of the map induced by an exact functor on `Ext(X, -)` is invariant under an
isomorphism of the target. -/
theorem bijective_mapExactFunctor_iff_of_iso_right (X : A) {Y Y' : A} (e : Y ≅ Y') (n : ℕ) :
    Function.Bijective (fun x : Ext X Y n => x.mapExactFunctor H) ↔
      Function.Bijective (fun x : Ext X Y' n => x.mapExactFunctor H) := by
  have hc : (fun x : Ext X Y' n => x.mapExactFunctor H) ∘
        (fun x : Ext X Y n => x.comp (Ext.mk₀ e.hom) (add_zero n)) =
      (fun x : Ext (H.obj X) (H.obj Y) n => x.comp (Ext.mk₀ (H.map e.hom)) (add_zero n)) ∘
        (fun x : Ext X Y n => x.mapExactFunctor H) := by
    funext x
    simp [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  constructor
  · intro h
    rw [← Function.Bijective.of_comp_iff _ (bijective_comp_mk₀ e.hom X n), hc]
    exact (bijective_comp_mk₀ (H.map e.hom) _ n).comp h
  · intro h
    rw [← Function.Bijective.of_comp_iff' (bijective_comp_mk₀ (H.map e.hom) (H.obj X) n), ← hc]
    exact h.comp (bijective_comp_mk₀ e.hom X n)

/-- Bijectivity of the map induced by an exact functor on `Ext(-, Y)` is invariant under an
isomorphism of the source. -/
theorem bijective_mapExactFunctor_iff_of_iso_left {X X' : A} (e : X' ≅ X) (Y : A) (n : ℕ) :
    Function.Bijective (fun x : Ext X Y n => x.mapExactFunctor H) ↔
      Function.Bijective (fun x : Ext X' Y n => x.mapExactFunctor H) := by
  have hc : (fun x : Ext X' Y n => x.mapExactFunctor H) ∘
        (fun x : Ext X Y n => (Ext.mk₀ e.hom).comp x (zero_add n)) =
      (fun x : Ext (H.obj X) (H.obj Y) n => (Ext.mk₀ (H.map e.hom)).comp x (zero_add n)) ∘
        (fun x : Ext X Y n => x.mapExactFunctor H) := by
    funext x
    simp [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  constructor
  · intro h
    rw [← Function.Bijective.of_comp_iff _ (bijective_mk₀_comp e.hom Y n), hc]
    exact (bijective_mk₀_comp (H.map e.hom) _ n).comp h
  · intro h
    rw [← Function.Bijective.of_comp_iff' (bijective_mk₀_comp (H.map e.hom) (H.obj Y) n), ← hc]
    exact h.comp (bijective_mk₀_comp e.hom Y n)

end Iso

variable (P : A ⥤ B) (P' : A' ⥤ B') (H : A ⥤ A') (H' : B ⥤ B')
  [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  [P'.Additive] [PreservesFiniteLimits P'] [PreservesFiniteColimits P']
  [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  [H'.Additive] [PreservesFiniteLimits H'] [PreservesFiniteColimits H']

/-- **Transfer along a commuting square of exact functors.** Let `P : A ⥤ B`, `P' : A' ⥤ B'`,
`H : A ⥤ A'` and `H' : B ⥤ B'` be exact, `θ : P ⋙ H' ⟶ H ⋙ P'` a natural transformation
invertible at `Y`, and `u : U ⟶ P X₀`. Composition of `Ext` classes is written in diagram
order with `≫` (`Ext.comp`), a morphism standing for its degree-zero class `Ext.mk₀`. Suppose
that `e ↦ u ≫ P(e)` is bijective on `Ext(X₀, Y)` and `e ↦ (H'(u) ≫ θ_{X₀}) ≫ P'(e)` is
bijective on `Ext(H X₀, H Y)`. Then `H` is bijective on `Ext(X₀, Y)` exactly when `H'` is
bijective on `Ext(U, P Y)`. -/
theorem bijective_mapExactFunctor_iff_of_comm (θ : P ⋙ H' ⟶ H ⋙ P') {X₀ Y : A} {U : B}
    (u : U ⟶ P.obj X₀) [IsIso (θ.app Y)] (n : ℕ)
    (hΦ : Function.Bijective
      (fun e : Ext X₀ Y n => (Ext.mk₀ u).comp (e.mapExactFunctor P) (zero_add n)))
    (hΦ' : Function.Bijective
      (fun e : Ext (H.obj X₀) (H.obj Y) n =>
        (Ext.mk₀ (H'.map u ≫ θ.app X₀)).comp (e.mapExactFunctor P') (zero_add n))) :
    Function.Bijective (fun e : Ext X₀ Y n => e.mapExactFunctor H) ↔
      Function.Bijective (fun e : Ext U (P.obj Y) n => e.mapExactFunctor H') := by
  have key : ∀ e : Ext X₀ Y n,
      (Ext.mk₀ (H'.map u ≫ θ.app X₀)).comp ((e.mapExactFunctor H).mapExactFunctor P')
          (zero_add n) =
        (((Ext.mk₀ u).comp (e.mapExactFunctor P) (zero_add n)).mapExactFunctor H').comp
          (Ext.mk₀ (θ.app Y)) (add_zero n) := by
    intro e
    have hθ := Ext.mapExactFunctor_comp_mk₀_natTransApp e θ
    rw [Ext.comp_mapExactFunctor, Ext.comp_mapExactFunctor] at hθ
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      Ext.comp_assoc_of_third_deg_zero, hθ, Ext.mk₀_comp_mk₀_assoc]
  have hR := bijective_comp_mk₀ (θ.app Y) (H'.obj U) n
  have hc : (fun e : Ext (H.obj X₀) (H.obj Y) n =>
        (Ext.mk₀ (H'.map u ≫ θ.app X₀)).comp (e.mapExactFunctor P') (zero_add n)) ∘
          (fun e : Ext X₀ Y n => e.mapExactFunctor H) =
      (fun x : Ext (H'.obj U) (H'.obj (P.obj Y)) n => x.comp (Ext.mk₀ (θ.app Y)) (add_zero n)) ∘
        (fun e : Ext U (P.obj Y) n => e.mapExactFunctor H') ∘
          (fun e : Ext X₀ Y n => (Ext.mk₀ u).comp (e.mapExactFunctor P) (zero_add n)) := by
    funext e
    exact key e
  constructor
  · intro h
    have h' := hΦ'.comp h
    rw [hc] at h'
    exact (Function.Bijective.of_comp_iff _ hΦ).1
      ((Function.Bijective.of_comp_iff' hR _).1 h')
  · intro h
    have h' := hR.comp (h.comp hΦ)
    have h'' : Function.Bijective ((fun e : Ext (H.obj X₀) (H.obj Y) n =>
        (Ext.mk₀ (H'.map u ≫ θ.app X₀)).comp (e.mapExactFunctor P') (zero_add n)) ∘
          (fun e : Ext X₀ Y n => e.mapExactFunctor H)) := by
      convert h' using 1
      · rfl
      · exact hc
    exact (Function.Bijective.of_comp_iff' hΦ' _).1 h''

end Langlands.CategoryTheory.ExtMapTransfer
