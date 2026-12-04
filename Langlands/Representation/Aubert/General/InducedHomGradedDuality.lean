import Langlands.Representation.Category.ContragredientAdjunction
import Langlands.Representation.Filtration.ActualGradedExtraction
import Langlands.Representation.Filtration.NonzeroMapGradedPiece
import Langlands.Representation.Smooth.Contragredient.HomDualityProof

/-! # Graded maps from the dual Jacquet module of an induction target -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Langlands.SmoothRep

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

@[simp]
theorem contragredientHom_zero {A B : SmoothRep.{0, uG, uV} ℂ G} :
    contragredientHom (0 : A ⟶ B) = 0 := by
  apply hom_ext'
  ext ℓ
  apply Subtype.ext
  apply LinearMap.ext
  intro a
  exact map_zero ℓ.val

/-- The smooth contragredient detects a nonzero morphism when compact open
subgroups are cofinal. -/
theorem contragredientHom_ne_zero (hG : CompactOpenCofinal G)
    {A B : SmoothRep.{0, uG, uV} ℂ G} {f : A ⟶ B} (hf : f ≠ 0) :
    contragredientHom f ≠ 0 := by
  intro h
  have hn := bidualHom_naturality f
  rw [h, contragredientHom_zero, comp_zero] at hn
  let : Mono (bidualHom B) := mono_bidualHom hG B
  exact hf ((cancel_mono (bidualHom B)).mp (by simpa only [zero_comp] using hn))

/-- Recover a nonzero map from a map between smooth contragredients when the
target of the recovered map is admissible. -/
theorem exists_ne_zero_of_contragredientHom (hG : CompactOpenCofinal G)
    {A B : SmoothRep.{0, uG, uV} ℂ G} (hB : B.IsAdmissible)
    {g : B.contragredient ⟶ A.contragredient} (hg : g ≠ 0) :
    ∃ f : A ⟶ B, f ≠ 0 := by
  obtain ⟨t, ht⟩ := (contragredientMap_bijective_of_bidual A.isSmooth B.isSmooth
    (smoothBidual_bijective hG B hB)).2 (hom g)
  let f : A ⟶ B := ofHom t
  have hfg : contragredientHom f = g := hom_ext' ht
  refine ⟨f, fun hz => hg ?_⟩
  rw [← hfg, hz, contragredientHom_zero]

end Langlands.SmoothRep

namespace Langlands.Aubert.General

open SmoothRep

universe uG uM uV

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type uM} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]

/-- Let normalized induction commute with the smooth dual at `X`. A nonzero
map from the induction of `X` to `Y` then gives a nonzero map from some grade
of the normalized Jacquet module of `Y`'s smooth dual to `X`'s smooth dual.
The filtration can be given on any isomorphic model `Z` of the dual of `Y`. -/
theorem exists_gradedHom_of_inducedHom
    {I : SmoothRep.{0, uM, uV} ℂ M ⥤ SmoothRep.{0, uG, uV} ℂ G}
    {J : SmoothRep.{0, uG, uV} ℂ G ⥤ SmoothRep.{0, uM, uV} ℂ M}
    (adj : J ⊣ I) [I.PreservesZeroMorphisms] (hG : CompactOpenCofinal G)
    {X : SmoothRep.{0, uM, uV} ℂ M} {Y Z : SmoothRep.{0, uG, uV} ℂ G}
    (e : (I.obj X).contragredient ≅ I.obj X.contragredient)
    (eY : Y.contragredient ≅ Z) {m : ℕ} (s : ObjectRepFiltration (J.obj Z).obj m)
    {f : I.obj X ⟶ Y} (hf : f ≠ 0) :
    ∃ i : Fin m, ∃ d : s.smoothGradedObject i ⟶ X.contragredient, d ≠ 0 := by
  let F := eY.inv ≫ contragredientHom f ≫ e.hom
  have hF : F ≠ 0 := by
    intro h
    apply contragredientHom_ne_zero hG hf
    have h' : contragredientHom f ≫ e.hom = 0 :=
      (cancel_epi eY.inv).mp (by simpa only [comp_zero] using h)
    exact (cancel_mono e.hom).mp (by simpa only [zero_comp] using h')
  let q := (adj.homEquiv Z X.contragredient).symm F
  have hq : q ≠ 0 := by
    intro h
    apply hF
    calc
      F = adj.homEquiv Z X.contragredient q :=
        ((adj.homEquiv Z X.contragredient).apply_symm_apply F).symm
      _ = 0 := by rw [h, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
  have hq' : hom q ≠ 0 := fun h => hq (hom_ext' h)
  obtain ⟨i, hi, hne⟩ := s.exists_mapFromGraded_ne_zero (hom q) hq'
  exact ⟨i, ofHom (s.mapFromGraded (hom q) i hi),
    fun h => hne (congrArg (fun d => hom d) h)⟩

end Langlands.Aubert.General
