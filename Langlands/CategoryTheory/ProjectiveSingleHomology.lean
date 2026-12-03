import Langlands.MathlibBase
import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Morphisms out of a shifted projective object in the derived category

Let `P` be a projective object of an abelian category `C`. For every object `E` of the derived
category, the cohomology functor `H⁰` induces a bijection from the morphisms `P[0] ⟶ E` onto the
morphisms `P ⟶ H⁰(E)`. More generally, if `U ≅ P[0]⟦-n⟧`, then `Hⁿ` induces a bijection from the
morphisms `U ⟶ E` onto the morphisms `Hⁿ(U) ⟶ Hⁿ(E)`.
-/

noncomputable section

namespace Langlands.CategoryTheory

open _root_.CategoryTheory Limits Pretriangulated

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

/-- A functor is bijective on the morphisms out of `S` if it is bijective on the morphisms out
of an object isomorphic to `S`. -/
theorem map_bijective_of_source_iso {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {S U : C} (e : S ≅ U)
    (h : ∀ Y : C, Function.Bijective (F.map : (U ⟶ Y) → (F.obj U ⟶ F.obj Y)))
    (Y : C) : Function.Bijective (F.map : (S ⟶ Y) → (F.obj S ⟶ F.obj Y)) := by
  constructor
  · intro f g hfg
    have he : e.inv ≫ f = e.inv ≫ g := (h Y).1 (by simp [hfg])
    simpa using congrArg (fun k => e.hom ≫ k) he
  · intro f
    obtain ⟨g, hg⟩ := (h Y).2 (F.map e.inv ≫ f)
    refine ⟨e.hom ≫ g, ?_⟩
    simp [hg]

/-- A morphism from a projective object in degree zero to a complex concentrated in negative
degrees vanishes. -/
theorem singleFunctor_zero_hom_eq_zero_of_projective
    (P : C) [Projective P] (E : DerivedCategory C) [E.IsLE (-1)]
    (f : (DerivedCategory.singleFunctor C 0).obj P ⟶ E) : f = 0 := by
  obtain ⟨K, hK, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isLE E (-1)
  let := hK
  have h : f ≫ e.hom = 0 :=
    DerivedCategory.from_singleFunctor_obj_eq_zero_of_projective
      (f ≫ e.hom) (-1) (by omega)
  simpa using (cancel_mono e.hom).1 (by simpa using h)

set_option backward.isDefEq.respectTransparency false in
/-- For a projective object `P`, the functor `H⁰` is bijective on the morphisms `P[0] ⟶ E`. -/
theorem homologyFunctor_zero_map_bijective_of_projective
    (P : C) [Projective P] (E : DerivedCategory C) :
    Function.Bijective (fun f : (DerivedCategory.singleFunctor C 0).obj P ⟶ E ↦
      (DerivedCategory.homologyFunctor C 0).map f) := by
  let t := DerivedCategory.TStructure.t (C := C)
  let S := (DerivedCategory.singleFunctor C 0).obj P
  let T := (t.triangleLTGE 0).obj E
  have hT := t.triangleLTGE_distinguished 0 E
  have : t.IsLE T.obj₁ (-1) := by
    change t.IsLE ((t.truncLT 0).obj E) (0 - 1)
    infer_instance
  have hv (f : S ⟶ T.obj₁) : f = 0 := singleFunctor_zero_hom_eq_zero_of_projective P _ f
  have hv' (f : S ⟶ T.obj₁⟦(1 : ℤ)⟧) : f = 0 := by
    have : t.IsLE (T.obj₁⟦(1 : ℤ)⟧) (-1) := by
      have : t.IsLE T.obj₁ (-1) := inferInstance
      have := t.isLE_shift T.obj₁ (-1) 1 (-2) (by omega)
      exact t.isLE_of_le _ (-2) (-1) (by omega)
    exact singleFunctor_zero_hom_eq_zero_of_projective P _ f
  have hpost : Function.Bijective (fun f : S ⟶ E ↦ f ≫ T.mor₂) := by
    constructor
    · intro f g h
      obtain ⟨a, ha⟩ := T.coyoneda_exact₂ hT (f - g) (by simp [h])
      rw [hv a, Limits.zero_comp] at ha
      exact sub_eq_zero.mp ha
    · intro g
      obtain ⟨f, hf⟩ := T.coyoneda_exact₃ hT g (hv' (g ≫ T.mor₃))
      exact ⟨f, hf.symm⟩
  let H := DerivedCategory.homologyFunctor C 0
  have hH : Function.Bijective (fun f : S ⟶ T.obj₃ ↦ H.map f) :=
    DerivedCategory.homologyFunctor_map_bijective_of_isLE_of_isGE 0
  have hπ : IsIso (H.map T.mor₂) :=
    DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app E 0 0 le_rfl
  constructor
  · intro f g h
    apply hpost.1
    apply hH.1
    simpa only [Functor.map_comp] using
      congrArg (fun a ↦ a ≫ H.map T.mor₂) h
  · intro g
    obtain ⟨a, ha⟩ := hH.2 (g ≫ H.map T.mor₂)
    obtain ⟨f, hf⟩ := hpost.2 a
    refine ⟨f, (cancel_mono (H.map T.mor₂)).1 ?_⟩
    change f ≫ T.mor₂ = a at hf
    change H.map a = g ≫ H.map T.mor₂ at ha
    rw [← H.map_comp, hf, ha]

/-- If `U ≅ P[0]⟦-n⟧` for a projective object `P`, the functor `Hⁿ` is bijective on the morphisms
`U ⟶ E`. -/
theorem homologyFunctor_map_bijective_of_iso_shift_single (P : C) [Projective P] (n : ℤ)
    {U : DerivedCategory C}
    (j : U ≅ (shiftFunctor (DerivedCategory C) (-n)).obj ((DerivedCategory.singleFunctor C 0).obj P))
    (E : DerivedCategory C) :
    Function.Bijective (fun f : U ⟶ E ↦ (DerivedCategory.homologyFunctor C n).map f) := by
  let H₀ := DerivedCategory.homologyFunctor C 0
  let e : (shiftFunctor (DerivedCategory C) n).obj U ≅ (DerivedCategory.singleFunctor C 0).obj P :=
    (shiftFunctor _ n).mapIso j ≪≫ (shiftFunctorCompIsoId _ (-n) n (neg_add_cancel n)).app _
  have h₀ : Function.Bijective (fun g : (shiftFunctor (DerivedCategory C) n).obj U ⟶
      (shiftFunctor (DerivedCategory C) n).obj E ↦ H₀.map g) :=
    map_bijective_of_source_iso H₀ e
      (fun Y ↦ homologyFunctor_zero_map_bijective_of_projective P Y) _
  have hs : Function.Bijective (fun f : U ⟶ E ↦ (shiftFunctor (DerivedCategory C) n).map f) :=
    ⟨(shiftFunctor _ n).map_injective, (shiftFunctor _ n).map_surjective⟩
  let α := (DerivedCategory.homologyFunctor C 0).shiftIso n 0 n (add_zero n)
  have hc := ((α.app U).homCongr (α.app E)).bijective
  have heq : (fun f : U ⟶ E ↦ (DerivedCategory.homologyFunctor C n).map f) =
      ((α.app U).homCongr (α.app E)) ∘ (fun g ↦ H₀.map g) ∘
        (fun f : U ⟶ E ↦ (shiftFunctor (DerivedCategory C) n).map f) := by
    funext f
    exact ((Iso.inv_comp_eq _).2 (α.hom.naturality f)).symm
  rw [heq]
  exact hc.comp (h₀.comp hs)

end Langlands.CategoryTheory
