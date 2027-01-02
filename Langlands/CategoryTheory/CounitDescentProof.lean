import Langlands.CategoryTheory.CounitDescent
import Mathlib.CategoryTheory.Adjunction.Lifting.Left
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! # Extending an isomorphism by the counit presentation -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category

namespace Langlands.CategoryTheory.AdjunctionLift

universe vA vB vZ uA uB uZ

variable {A : Type uA} {B : Type uB} {Z : Type uZ}
  [Category.{vA} A] [Category.{vB} B] [Category.{vZ} Z]
  {i : B ⥤ A} {r : A ⥤ B} (a : i ⊣ r) {F E : A ⥤ Z} {γ : i ⋙ F ≅ i ⋙ E}

/-- Testing the counit at each induced object suffices for naturality on the full image. -/
theorem naturalOnImage_iff_counit (γ : i ⋙ F ≅ i ⋙ E) :
    NaturalOnImage γ ↔ ∀ W : B,
      F.map (a.counit.app (i.obj W)) ≫ γ.hom.app W =
        γ.hom.app (r.obj (i.obj W)) ≫ E.map (a.counit.app (i.obj W)) := by
  refine ⟨fun h W => h _ W _, ?_⟩
  intro h Y W f
  let g := a.homEquiv Y (i.obj W) f
  have hg : i.map g ≫ a.counit.app (i.obj W) = f := (a.eq_unit_comp_map_iff f g).mp rfl
  rw [← hg, F.map_comp, E.map_comp, assoc, h W, ← assoc, dsimp% γ.hom.naturality g, assoc]

private theorem inverse_on_image (h : NaturalOnImage γ) : NaturalOnImage γ.symm := by
  intro Y W f
  change E.map f ≫ γ.inv.app W = γ.inv.app Y ≫ F.map f
  rw [← cancel_epi (γ.hom.app Y), ← assoc, ← h Y W f, assoc]
  simp

variable [IsRegularEpiCategory A] [r.Faithful] [PreservesColimitsOfShape WalkingParallelPair F]

private theorem epi_map_counit (F : A ⥤ Z) [PreservesColimitsOfShape WalkingParallelPair F]
    (X : A) : Epi (F.map (a.counit.app X)) := by
  let q := fun Y => regularEpiOfEpi (a.counit.app Y)
  exact Cofork.IsColimit.epi
    (isColimitCoforkMapOfIsColimit F _ (LiftLeftAdjoint.counitCoequalizes a q X))

private theorem descend_component (h : NaturalOnImage γ) (X : A) :
    ∃ b : F.obj X ⟶ E.obj X,
      F.map (a.counit.app X) ≫ b = γ.hom.app (r.obj X) ≫ E.map (a.counit.app X) := by
  let q := fun Y => regularEpiOfEpi (a.counit.app Y)
  let c := isColimitCoforkMapOfIsColimit F _ (LiftLeftAdjoint.counitCoequalizes a q X)
  have w : F.map (i.map (r.map (a.counit.app X))) ≫ γ.hom.app (r.obj X) ≫
      E.map (a.counit.app X) = F.map (a.counit.app (i.obj (r.obj X))) ≫
        γ.hom.app (r.obj X) ≫ E.map (a.counit.app X) := by
    have hn := h (r.obj (i.obj (r.obj X))) (r.obj X)
    rw [← assoc, ← assoc, hn, hn, assoc, assoc,
      ← E.map_comp, ← E.map_comp, dsimp% a.counit_naturality (a.counit.app X)]
  obtain ⟨b, hb⟩ := Cofork.IsColimit.desc' c (γ.hom.app (r.obj X) ≫ E.map (a.counit.app X)) w
  exact ⟨b, hb⟩

include a in
private theorem extend_hom (h : NaturalOnImage γ) :
    ∃ t : F ⟶ E, ∀ Y, t.app (i.obj Y) = γ.hom.app Y := by
  choose b hb using descend_component a h
  have nat : ∀ ⦃X Y : A⦄ (f : X ⟶ Y), F.map f ≫ b Y = b X ≫ E.map f := by
    intro X Y f
    have := epi_map_counit a F X
    rw [← cancel_epi (F.map (a.counit.app X)), ← F.map_comp_assoc,
      ← a.counit_naturality f, F.map_comp_assoc, hb, ← assoc,
      dsimp% γ.hom.naturality (r.map f), assoc, ← E.map_comp, a.counit_naturality f,
      E.map_comp, ← assoc (F.map (a.counit.app X)), hb, assoc]
  refine ⟨⟨b, nat⟩, fun Y => ?_⟩
  have := epi_map_counit a F (i.obj Y)
  change b (i.obj Y) = _
  rw [← cancel_epi (F.map (a.counit.app (i.obj Y))), hb]
  exact (h _ Y _).symm

include a in
/-- A transformation out of a coequalizer-preserving functor is determined on induced objects. -/
theorem hom_ext_on_image {s t : F ⟶ E} (h : ∀ Y, s.app (i.obj Y) = t.app (i.obj Y)) : s = t := by
  ext X
  have := epi_map_counit a F X
  rw [← cancel_epi (F.map (a.counit.app X)), dsimp% s.naturality (a.counit.app X),
    dsimp% t.naturality (a.counit.app X), h]

variable [PreservesColimitsOfShape WalkingParallelPair E]

include a in
/-- Extend the given comparison and its inverse, then check the inverse identities on the image. -/
theorem NaturalOnImage.existsUnique_extension (h : NaturalOnImage γ) :
    ∃! β : F ≅ E, Functor.isoWhiskerLeft i β = γ := by
  obtain ⟨s, hs⟩ := extend_hom a h
  obtain ⟨t, ht⟩ := extend_hom a (inverse_on_image h)
  have st : s ≫ t = 𝟙 F := by
    apply hom_ext_on_image a
    intro Y
    simp [hs, ht]
  have ts : t ≫ s = 𝟙 E := by
    apply hom_ext_on_image a
    intro Y
    simp [hs, ht]
  refine ⟨⟨s, t, st, ts⟩, ?_, ?_⟩
  · ext Y
    exact hs Y
  · intro β hβ
    apply Iso.ext
    apply hom_ext_on_image a
    intro Y
    exact (congrArg (fun e : i ⋙ F ≅ i ⋙ E => e.hom.app Y) hβ).trans (hs Y).symm

/-- The counit test and the unique extension criterion for a prescribed isomorphism. -/
theorem counitDescent : CounitDescentStatement.{vA,vB,vZ,uA,uB,uZ} := by
  intro A B Z _ _ _ _ i r a _ F E _ _ γ
  refine ⟨naturalOnImage_iff_counit a γ, fun h => h.existsUnique_extension a, ?_⟩
  rintro ⟨β, rfl, _⟩ Y W f
  exact β.hom.naturality f

end Langlands.CategoryTheory.AdjunctionLift
