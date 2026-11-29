import Langlands.AlgebraicGeometry.RelativeFormTransport
import Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof

/-! # Global frames of relative differentials are invariant under unital families -/

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Langlands.Scheme

open Langlands.Scheme.Modules

variable {B S : AlgebraicGeometry.Scheme.{u}} (f : B ⟶ S)

/-- On global sections over the whole space, `appLE` is `appTop`. -/
lemma appLE_top_top {X Y : AlgebraicGeometry.Scheme.{u}} (g : X ⟶ Y)
    (h : (⊤ : X.Opens) ≤ g ⁻¹ᵁ ⊤) : g.appLE ⊤ ⊤ h = g.appTop :=
  g.appLE_eq_app

/-- The section `x ↦ (x, η(f x))` of `B ×_S B` over the first factor, i.e. the inclusion
of the fibre of the second projection over the section `η`. -/
def unitFibreInclusion (η : S ⟶ B) (hη : η ≫ f = 𝟙 S) : B ⟶ pullback f f :=
  pullback.lift (𝟙 B) (f ≫ η) (by rw [Category.id_comp, Category.assoc, hη, Category.comp_id])

@[reassoc (attr := simp)]
lemma unitFibreInclusion_fst (η : S ⟶ B) (hη : η ≫ f = 𝟙 S) :
    unitFibreInclusion f η hη ≫ pullback.fst f f = 𝟙 B :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma unitFibreInclusion_snd (η : S ⟶ B) (hη : η ≫ f = 𝟙 S) :
    unitFibreInclusion f η hη ≫ pullback.snd f f = f ≫ η :=
  pullback.lift_snd _ _ _

variable [Smooth f] [IsProper f] [GeometricallyConnected f]

/-- A global function on `B ×_S B` is determined by its restriction to the fibre of the
second projection over a section. -/
lemma unitFibreInclusion_appTop_injective (η : S ⟶ B) (hη : η ≫ f = 𝟙 S) :
    Function.Injective (unitFibreInclusion f η hη).appTop := by
  have : IsIso (pullback.snd f f).appTop :=
    Langlands.AlgebraicGeometry.smoothProperConnectedGlobalFunctions _ _ (pullback.snd f f)
      inferInstance inferInstance inferInstance ⊤
  have : IsIso f.appTop :=
    Langlands.AlgebraicGeometry.smoothProperConnectedGlobalFunctions _ _ f
      inferInstance inferInstance inferInstance ⊤
  have key : ∀ k, (unitFibreInclusion f η hη).appTop
      ((pullback.snd f f).appTop (f.appTop k)) = f.appTop k := by
    intro k
    have hc : unitFibreInclusion f η hη ≫ pullback.snd f f ≫ f = f := by
      rw [unitFibreInclusion_snd_assoc, hη, Category.comp_id]
    have h2 := congrArg (fun φ => φ.appTop k) hc
    simpa only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply] using h2
  intro c c' hcc
  obtain ⟨d, rfl⟩ := (ConcreteCategory.bijective_of_isIso (pullback.snd f f).appTop).2 c
  obtain ⟨d', rfl⟩ := (ConcreteCategory.bijective_of_isIso (pullback.snd f f).appTop).2 c'
  obtain ⟨k, rfl⟩ := (ConcreteCategory.bijective_of_isIso f.appTop).2 d
  obtain ⟨k', rfl⟩ := (ConcreteCategory.bijective_of_isIso f.appTop).2 d'
  rw [key, key] at hcc
  rw [(ConcreteCategory.bijective_of_isIso f.appTop).1 hcc]

variable {κ : Type u} [Fintype κ]

/-- Transport along a family of endomorphisms of `B` parametrized by `B` which is the
identity over the section `η` fixes every global frame of `Ω_{B/S}`. The transported frame
is obtained by pulling back along the first projection to the differentials relative to the
second projection, by base change of `f` along `f`. -/
theorem formTransport_globalSectionBasis_of_unitFibre (η : S ⟶ B) (hη : η ≫ f = 𝟙 S)
    (E : SheafOfModules.free (R := B.ringCatSheaf) κ ≅ relativeDifferentials f)
    (m : pullback f f ⟶ B) (wm : m ≫ f = pullback.snd f f ≫ f)
    (hm : unitFibreInclusion f η hη ≫ m = 𝟙 B)
    {V : (pullback f f).Opens} (h : V ≤ m ⁻¹ᵁ ⊤) (i : κ) :
    formTransport m f wm h (globalSectionBasis E ⊤ i) =
      globalSectionBasis (baseChangeFrame f f E) V i := by
  classical
  have hT : (⊤ : (pullback f f).Opens) ≤ m ⁻¹ᵁ ⊤ := fun _ _ => trivial
  suffices H : formTransport m f wm hT (globalSectionBasis E ⊤ i) =
      globalSectionBasis (baseChangeFrame f f E) ⊤ i by
    rw [← formTransport_restrict m f wm hT (le_top : V ≤ ⊤), H, globalSectionBasis_restrict]
  let j := unitFibreInclusion f η hη
  have wj : j ≫ pullback.snd f f = f ≫ η := unitFibreInclusion_snd f η hη
  have hj : (⊤ : B.Opens) ≤ j ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have hp : (⊤ : (pullback f f).Opens) ≤ pullback.fst f f ⁻¹ᵁ ⊤ := fun _ _ => trivial
  let τ := formTransport j η wj hj
  let bE := globalSectionBasis E ⊤
  let bF := globalSectionBasis (baseChangeFrame f f E) ⊤
  have hηf : 𝟙 B ≫ f = f ≫ 𝟙 S := by simp
  have h1 : τ (formTransport m f wm hT (bE i)) = bE i := by
    rw [← formTransport_comp j m η f wj wm hT hj (fun _ _ => trivial),
      formTransport_congr (W := ⊤) (V := ⊤) hm hη _ hηf _ (fun _ _ => trivial), formTransport_id]
    exact globalSectionBasis_restrict E _ i
  have h2 : ∀ k, τ (bF k) = bE k := by
    intro k
    rw [globalSectionBasis_baseChangeFrame f f E hp k,
      ← formTransport_comp j (pullback.fst f f) η f wj pullback.condition hp hj
        (fun _ _ => trivial),
      formTransport_congr (W := ⊤) (V := ⊤) (unitFibreInclusion_fst f η hη) hη _ hηf _
        (fun _ _ => trivial),
      formTransport_id]
    exact globalSectionBasis_restrict E _ k
  set ω := formTransport m f wm hT (bE i)
  have h3 : ∑ k, (j.appLE ⊤ ⊤ hj).hom (bF.equivFun ω k) • bE k = bE i := by
    rw [← h1]
    conv_rhs => rw [← bF.sum_equivFun ω]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.map_smulₛₗ, h2]
  have h4 : (fun k => (j.appLE ⊤ ⊤ hj).hom (bF.equivFun ω k)) = Pi.single i 1 := by
    have := congrArg bE.equivFun h3
    rw [← Module.Basis.equivFun_symm_apply, LinearEquiv.apply_symm_apply] at this
    rw [this]
    funext k
    rw [Module.Basis.equivFun_self]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik, Ne.symm hik]
  have h5 : bF.equivFun ω = bF.equivFun (bF i) := by
    funext k
    rw [Module.Basis.equivFun_self]
    apply unitFibreInclusion_appTop_injective f η hη
    have hk := congrFun h4 k
    simp only [appLE_top_top] at hk
    change j.appTop (bF.equivFun ω k) = j.appTop (if i = k then 1 else 0)
    rw [hk]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik, Ne.symm hik]
  exact bF.equivFun.injective h5

/-- Translating by a family of points `s` of `B` parametrized by `T` fixes every global
frame: for `L : X ⟶ B ×_S B` with second component `fX ≫ s`, transporting the frame along
`L ≫ m` agrees with transporting it along the first component `L ≫ pr₁`. -/
theorem formTransport_globalSectionBasis_translate (η : S ⟶ B) (hη : η ≫ f = 𝟙 S)
    (E : SheafOfModules.free (R := B.ringCatSheaf) κ ≅ relativeDifferentials f)
    (m : pullback f f ⟶ B) (wm : m ≫ f = pullback.snd f f ≫ f)
    (hm : unitFibreInclusion f η hη ≫ m = 𝟙 B)
    {X T : AlgebraicGeometry.Scheme.{u}} (fX : X ⟶ T) (tS : T ⟶ S) (s : T ⟶ B)
    (hs : s ≫ f = tS) (L : X ⟶ pullback f f) (hL : L ≫ pullback.snd f f = fX ≫ s)
    (w : (L ≫ m) ≫ f = fX ≫ tS) (w' : (L ≫ pullback.fst f f) ≫ f = fX ≫ tS)
    {V : X.Opens} (h : V ≤ (L ≫ m) ⁻¹ᵁ ⊤) (h' : V ≤ (L ≫ pullback.fst f f) ⁻¹ᵁ ⊤)
    (i : κ) :
    formTransport (L ≫ m) tS w h (globalSectionBasis E ⊤ i) =
      formTransport (L ≫ pullback.fst f f) tS w' h' (globalSectionBasis E ⊤ i) := by
  have hT : (⊤ : (pullback f f).Opens) ≤ m ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have hp : (⊤ : (pullback f f).Opens) ≤ pullback.fst f f ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have hL' : V ≤ L ⁻¹ᵁ ⊤ := fun _ _ => trivial
  rw [formTransport_congr rfl hs.symm w
      (by rw [Category.assoc, wm, ← Category.assoc, hL, Category.assoc]) h h,
    formTransport_comp L m s f hL wm hT hL' h,
    formTransport_globalSectionBasis_of_unitFibre f η hη E m wm hm hT i,
    globalSectionBasis_baseChangeFrame f f E hp i,
    ← formTransport_comp L (pullback.fst f f) s f hL pullback.condition hp hL' h']
  exact formTransport_congr rfl hs _ _ _ _ _

end Langlands.Scheme
