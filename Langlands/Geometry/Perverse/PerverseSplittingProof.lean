import Langlands.Geometry.Perverse.PerverseSplitting
import Langlands.Geometry.Perverse.MiddleAmplitudeProof

/-! # From split truncation steps to a finite direct sum -/

noncomputable section

universe u v w w'

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped CategoryTheory.Obj ZeroObject

namespace Langlands.Geometry.Perverse

section Biproduct

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type w} [Category.{w'} D] [Preadditive D]
  {J : Type*} [Fintype J] (P : J → C) [HasBiproduct P] (F : C ⥤ D) [F.Additive]

private lemma sum_projections :
    ∑ j, F.map (biproduct.π P j) ≫ F.map (biproduct.ι P j) = 𝟙 (F.obj (⨁ P)) := by
  simp only [← F.map_comp, ← F.map_sum, biproduct.total, F.map_id]

private lemma zero_biproduct (h : ∀ j, IsZero (F.obj (P j))) :
    IsZero (F.obj (⨁ P)) := by
  rw [IsZero.iff_id_eq_zero, ← sum_projections P F]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [(h j).eq_of_src (F.map (biproduct.ι P j)) 0, comp_zero]

private lemma single_piece {K : C} (s : ∀ j, P j ⟶ K) (i : J)
    (h : ∀ j, j ≠ i → IsZero (F.obj (P j))) (hi : IsIso (F.map (s i))) :
    IsIso (F.map (biproduct.desc s)) := by
  have : IsIso (F.map (biproduct.ι P i)) := by
    refine ⟨F.map (biproduct.π P i), by rw [← F.map_comp, biproduct.ι_π_self, F.map_id], ?_⟩
    rw [← sum_projections P F, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    intro j _ hj
    rw [(h j hj).eq_of_src (F.map (biproduct.ι P j)) 0, comp_zero]
  exact IsIso.of_isIso_fac_left (f := F.map (biproduct.ι P i)) (h := F.map (s i))
    (by rw [← F.map_comp, biproduct.ι_desc])

end Biproduct

section Splitting

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (t : Triangulated.TStructure C)

private lemma split_zero_step (L : C)
    (h : (t.truncGEδLE (-1) 0 (by decide)).app ((t.truncLE 0).obj L) = 0) :
    ∃ s : (t.homology₀.obj L).obj ⟶ L, IsIso (t.homology₀.map s) := by
  let A := (t.truncLE 0).obj L
  change ∃ s : (t.truncGE 0).obj A ⟶ L, IsIso (t.homology₀.map s)
  have hd := t.triangleLEGE_distinguished (-1) 0 (by decide) A
  have hsec : ∃ s : (t.truncGE 0).obj A ⟶ A, 𝟙 _ = s ≫ (t.truncGEπ 0).app A :=
    Triangle.coyoneda_exact₃ _ hd (𝟙 _) (by rw [Category.id_comp]; exact h)
  obtain ⟨s, hs⟩ := hsec
  have : IsIso (t.homology₀.map s) :=
    IsIso.of_isIso_fac_right (f := t.homology₀.map ((t.truncGEπ 0).app A)) (h := 𝟙 _)
      (by rw [← Functor.map_comp, ← hs, t.homology₀.map_id])
  refine ⟨s ≫ (t.truncLEι 0).app L, ?_⟩
  rw [Functor.map_comp]
  infer_instance

private lemma split_step (K : C) (i : ℤ)
    (h : (t.truncGEδLE (-1) 0 (by decide)).app ((t.truncLE 0).obj (K⟦i⟧)) = 0) :
    ∃ s : (t.homology₀.obj (K⟦i⟧)).obj⟦-i⟧ ⟶ K,
      IsIso (t.homology₀.map ((shiftFunctor C i).map s)) := by
  obtain ⟨s, hs⟩ := split_zero_step t _ h
  refine ⟨(shiftFunctor C i).preimage ((shiftNegShift _ i).hom ≫ s), ?_⟩
  rw [Functor.map_preimage, Functor.map_comp]
  infer_instance

private lemma off_degree (hb : ∀ L : C, t.bounded L) (K : C) {i j : ℤ} (h : j ≠ i) :
    IsZero (t.homology₀.obj ((t.homology₀.obj (K⟦j⟧)).obj⟦-j⟧⟦i⟧)) := by
  let A := (t.homology₀.obj (K⟦j⟧)).obj
  obtain ⟨h₁, h₂⟩ := (t.mem_heart_iff A).mp (t.homology₀.obj (K⟦j⟧)).property
  rcases lt_or_gt_of_ne h with h | h
  · exact (isLE_iff_vanishing t _ (hb (A⟦-j⟧)).2 j).mp (t.isLE_shift A 0 (-j) j) i h
  · exact (isGE_iff_vanishing t _ (hb (A⟦-j⟧)).1 j).mp (t.isGE_shift A 0 (-j) j) i h

/-- Sections of the successive truncation projections induce a splitting
over any interval containing the amplitude of the object. -/
theorem splitting_of_vanishing (hb : ∀ L : C, t.bounded L) (K : C)
    (h : ∀ i : ℤ, (t.truncGEδLE (-1) 0 (by decide)).app ((t.truncLE 0).obj (K⟦i⟧)) = 0)
    (a b : ℤ) (ha : t.IsGE K a) (hb' : t.IsLE K b) :
    Nonempty (K ≅ ⨁ fun j : Set.Icc a b ↦ (t.homology₀.obj (K⟦j.val⟧)).obj⟦-j.val⟧) := by
  let P := fun j : Set.Icc a b ↦ (t.homology₀.obj (K⟦j.val⟧)).obj⟦-j.val⟧
  choose s hs using fun j : Set.Icc a b ↦ split_step t K j.val (h j.val)
  let f : (⨁ P) ⟶ K := biproduct.desc (f := P) s
  suffices IsIso f from ⟨(asIso f).symm⟩
  apply isIso_of_cohomology t hb
  intro i
  let H := shiftFunctor C i ⋙ t.homology₀
  change IsIso (H.map f)
  by_cases hi : i ∈ Set.Icc a b
  · refine single_piece P H s ⟨i, hi⟩ (fun j hj ↦ ?_) (hs ⟨i, hi⟩)
    exact off_degree t hb K (show j.val ≠ i from fun e ↦ hj (Subtype.ext e))
  refine (zero_biproduct P H fun j ↦ ?_).isIso ?_ _
  · exact off_degree t hb K (show j.val ≠ i from fun e ↦ hi (e ▸ j.property))
  · simp only [Set.mem_Icc] at hi
    by_cases hia : i < a
    · exact (isGE_iff_vanishing t K (hb K).1 a).mp ha i hia
    · exact (isLE_iff_vanishing t K (hb K).2 b).mp hb' i (by omega)

end Splitting

attribute [local instance 30000] adicDerived

theorem perverseSplitting : PerverseSplittingStatement.{u} := by
  intro F _ hF ℓ _ hne X _ p _ _
  obtain ⟨_, h, hb, _⟩ := middleAmplitude F hF ℓ hne X p
  refine ⟨h, fun K hv a b ha hb' ↦ ?_⟩
  exact splitting_of_vanishing (middleTStructure ℓ X h) hb K hv a b ⟨ha⟩ ⟨hb'⟩

end Langlands.Geometry.Perverse
