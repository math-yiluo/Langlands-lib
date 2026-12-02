import Langlands.AlgebraicGeometry.Picard.CocycleLineBundleFrame
import Langlands.AlgebraicGeometry.Picard.CocycleLineBundlePullback

/-! # Descending frame cocycles along a finite family of morphisms

Let `ν i : Z i ⟶ Y` be finitely many morphisms of schemes and `N i` a sheaf of modules on
`Z i`. Suppose that the opens `T a` cover `Y`, that `N i` has a frame over every preimage
`ν i ⁻¹ᵁ T a`, and that any two distinct members of the cover meet inside an open `Y₀` over
whose opens `W` the map `Γ(Y, W) → ∏ i, Γ(Z i, ν i ⁻¹ᵁ W)` is bijective. Then the transition
units of the frames descend to a unit cocycle on the cover `T`, and the line bundle glued from
it pulls back to `N i` along every `ν i`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AbelianScheme.NodalPicardLocalLift

open Langlands.AlgebraicGeometry.Picard.CocycleGluing

/-- The transition unit of a frame with respect to itself is `1`. -/
private lemma frameCocycle_self {X : Scheme.{u}} {M : X.Modules} {ι : Type u} {T : ι → X.Opens}
    (e : ∀ a, Γ(M, T a)) (he : ∀ a, Scheme.Modules.IsFrameOn (e a) (T a)) (a : ι) :
    frameCocycle e he a a = 1 :=
  Units.ext (frameCoeff_eq (he a) _ (one_smul _ _))

variable {n : ℕ} {Y : Scheme.{u}} {Z : Fin n → Scheme.{u}} (ν : ∀ i, Z i ⟶ Y)
  (N : ∀ i, (Z i).Modules) (Y₀ : Y.Opens) {ι : Type u} (T : ι → Y.Opens)
  (s : ∀ i a, Γ(N i, ν i ⁻¹ᵁ T a))
  (hs : ∀ i a, Scheme.Modules.IsFrameOn (s i a) (ν i ⁻¹ᵁ T a))

include hs in
/-- **Descent of frame cocycles.** Let the opens `T a` cover `Y`, let `s i a` be a frame of
`N i` over `ν i ⁻¹ᵁ T a`, and let any two distinct `T a` meet inside an open `Y₀` such that
`f ↦ ((ν i).app W f)ᵢ` is bijective for every open `W ≤ Y₀`. Then there is a unit cocycle `h`
on the cover `T` such that the pullback along every `ν i` of the line bundle glued from `h` is
isomorphic to `N i`. -/
theorem exists_cocycle_pullback_iso
    (hbij : ∀ W : Y.Opens, W ≤ Y₀ →
      Function.Bijective fun (f : Γ(Y, W)) (i : Fin n) ↦ (ν i).app W f)
    (hT : (⨆ a, T a) = ⊤) (hTT : ∀ a b, a ≠ b → T a ⊓ T b ≤ Y₀) :
    ∃ h : ∀ a b : ι, (Γ(Y, T a ⊓ T b))ˣ, IsCocycle h ∧
      ∀ i, Nonempty ((Scheme.Modules.pullback (ν i)).obj (glued h) ≅ N i) := by
  classical
  -- The transition units of the frames.
  let g : ∀ i, ∀ a b : ι, (Γ(Z i, ν i ⁻¹ᵁ T a ⊓ ν i ⁻¹ᵁ T b))ˣ := fun i ↦
    frameCocycle (s i) (hs i)
  have hg : ∀ i, IsCocycle (g i) := fun i ↦
    isCocycle_of_isTransition (hs i) (isTransition_frameCocycle (hs i))
  -- Descend the units on overlaps of distinct members.
  have key : ∀ a b, a ≠ b → ∃ h : (Γ(Y, T a ⊓ T b))ˣ,
      ∀ i, (ν i).app (T a ⊓ T b) (h : Γ(Y, T a ⊓ T b)) =
        (g i a b : Γ(Z i, ν i ⁻¹ᵁ T a ⊓ ν i ⁻¹ᵁ T b)) := by
    intro a b hab
    obtain ⟨f, hf⟩ := (hbij _ (hTT a b hab)).2
      (fun i ↦ (g i a b : Γ(Z i, ν i ⁻¹ᵁ T a ⊓ ν i ⁻¹ᵁ T b)))
    obtain ⟨f', hf'⟩ := (hbij _ (hTT a b hab)).2
      (fun i ↦ ((g i a b)⁻¹ : (Γ(Z i, ν i ⁻¹ᵁ T a ⊓ ν i ⁻¹ᵁ T b))ˣ).val)
    have h1 : f * f' = 1 := by
      refine (hbij _ (hTT a b hab)).1 (funext fun i ↦ ?_)
      have e1 := congrFun hf i
      have e2 := congrFun hf' i
      dsimp only at e1 e2 ⊢
      rw [map_mul, e1, e2, map_one]
      exact Units.mul_inv _
    exact ⟨⟨f, f', h1, by rw [mul_comm]; exact h1⟩, fun i ↦ congrFun hf i⟩
  let h : ∀ a b : ι, (Γ(Y, T a ⊓ T b))ˣ := fun a b ↦
    if hab : a = b then 1 else Classical.choose (key a b hab)
  have hh : ∀ a b i, (ν i).app (T a ⊓ T b) (h a b : Γ(Y, T a ⊓ T b)) =
      (g i a b : Γ(Z i, ν i ⁻¹ᵁ T a ⊓ ν i ⁻¹ᵁ T b)) := by
    intro a b i
    by_cases hab : a = b
    · subst hab
      have h1 : h a a = 1 := dite_eq_left rfl
      have h2 : g i a a = 1 := frameCocycle_self (s i) (hs i) a
      rw [h1, h2, Units.val_one, Units.val_one, map_one]
    · have h1 : h a b = Classical.choose (key a b hab) := dite_eq_right hab
      rw [h1]
      exact Classical.choose_spec (key a b hab) i
  have hcoc : IsCocycle h := by
    intro a b c
    by_cases habc : a = b ∧ b = c
    · obtain ⟨rfl, rfl⟩ := habc
      have h1 : h a a = 1 := dite_eq_left rfl
      rw [h1, Units.val_one, map_one, mul_one]
    · have hW : T a ⊓ T b ⊓ T c ≤ Y₀ := by
        by_cases hab : a = b
        · have hbc : b ≠ c := fun hbc ↦ habc ⟨hab, hbc⟩
          exact (le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans (hTT b c hbc)
        · exact inf_le_left.trans (hTT a b hab)
      refine (hbij _ hW).1 (funext fun i ↦ ?_)
      dsimp only
      rw [map_mul, Scheme.Hom.app_eq_appLE, appLE_res, appLE_res, appLE_res,
        ← res_app (ν i) (U := T a ⊓ T b), ← res_app (ν i) (U := T b ⊓ T c),
        ← res_app (ν i) (U := T a ⊓ T c), hh, hh, hh]
      exact cocycle_res (g i) (hg i) a b c _ _ _
  refine ⟨h, hcoc, fun i ↦ ?_⟩
  have heq : pullbackCocycle (ν i) h = g i := by
    funext a b
    refine Units.ext ?_
    rw [pullbackCocycle_val, ← hh a b i, Scheme.Hom.app_eq_appLE]
    rfl
  have hT' : (⨆ a, ν i ⁻¹ᵁ T a) = ⊤ := (ν i).iSup_preimage_eq_top hT
  refine ⟨pullbackIso (ν i) h hT hcoc ≪≫ ?_⟩
  rw [heq]
  exact (frameIso (hs i) (isTransition_frameCocycle (hs i)) hT').symm

end Langlands.AbelianScheme.NodalPicardLocalLift
