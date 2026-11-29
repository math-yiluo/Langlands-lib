import Mathlib.Algebra.Homology.Homotopy
import Mathlib.CategoryTheory.Idempotents.HomologicalComplex

/-! # Removing the split boundaries in the first two cochain degrees -/

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Cohomology.ModuleComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Splittings of the first two differentials with the second reverse map
landing in the complement of the image of the first differential. -/
structure LowDegreeCochainSplitting (K : CochainComplex C ℕ) where
  reverseZero : K.X 1 ⟶ K.X 0
  reverseOne : K.X 2 ⟶ K.X 1
  zero_retraction : K.d 0 1 ≫ reverseZero = 𝟙 _
  one_section : K.d 1 2 ≫ reverseOne ≫ K.d 1 2 = K.d 1 2
  one_retraction : reverseOne ≫ K.d 1 2 ≫ reverseOne = reverseOne
  reverse_comp_zero : reverseOne ≫ reverseZero = 0

namespace LowDegreeCochainSplitting

variable {K : CochainComplex C ℕ}

/-- Modify a generalized inverse of the second differential by the
projection to the complement of the image of the first differential. -/
def ofReverseMaps (r₀ : K.X 1 ⟶ K.X 0) (r₁ : K.X 2 ⟶ K.X 1)
    (h₀ : K.d 0 1 ≫ r₀ = 𝟙 _)
    (h₁ : K.d 1 2 ≫ r₁ ≫ K.d 1 2 = K.d 1 2)
    (h₁' : r₁ ≫ K.d 1 2 ≫ r₁ = r₁) : LowDegreeCochainSplitting K := by
  let r := r₁ - r₁ ≫ r₀ ≫ K.d 0 1
  have hd : r ≫ K.d 1 2 = r₁ ≫ K.d 1 2 := by
    simp only [r, sub_comp, Category.assoc, HomologicalComplex.d_comp_d, comp_zero, sub_zero]
  refine ⟨r₀, r, h₀, ?_, ?_, ?_⟩
  · rw [hd, h₁]
  · rw [← Category.assoc, hd]
    simp only [r, comp_sub, Category.assoc, h₁']
    simpa only [Category.assoc] using congrArg (fun t => r₁ - t ≫ r₀ ≫ K.d 0 1) h₁'
  · have e : r₁ ≫ r₀ ≫ K.d 0 1 ≫ r₀ = r₁ ≫ r₀ := by
      rw [h₀, Category.comp_id]
    simp only [r, sub_comp, Category.assoc, e, sub_self]

variable (s : LowDegreeCochainSplitting K)

private def reverse : ∀ i j, K.X i ⟶ K.X j
  | 1, 0 => s.reverseZero
  | 2, 1 => s.reverseOne
  | _, _ => 0

private lemma reverse_shape (i j : ℕ) (h : ¬ (ComplexShape.up ℕ).Rel j i) :
    s.reverse i j = 0 := by
  rcases i with _ | _ | _ | i <;> rcases j with _ | _ | j <;> first | rfl | exact (h rfl).elim

private def boundaryProjection : K ⟶ K :=
  Homotopy.nullHomotopicMap s.reverse

private lemma boundaryProjection_zero : s.boundaryProjection.f 0 = 𝟙 _ := by
  change (Homotopy.nullHomotopicMap s.reverse).f 0 = _
  rw [Homotopy.nullHomotopicMap_f_of_not_rel_right (show (ComplexShape.up ℕ).Rel 0 1 from rfl)
    (by intro i; change ¬ i + 1 = 0; omega), reverse, s.zero_retraction]

private lemma boundaryProjection_one :
    s.boundaryProjection.f 1 = K.d 1 2 ≫ s.reverseOne + s.reverseZero ≫ K.d 0 1 :=
  Homotopy.nullHomotopicMap_f (show (ComplexShape.up ℕ).Rel 0 1 from rfl)
    (show (ComplexShape.up ℕ).Rel 1 2 from rfl) s.reverse

private lemma boundaryProjection_two :
    s.boundaryProjection.f 2 = s.reverseOne ≫ K.d 1 2 := by
  change (Homotopy.nullHomotopicMap s.reverse).f 2 = _
  rw [Homotopy.nullHomotopicMap_f (show (ComplexShape.up ℕ).Rel 1 2 from rfl)
    (show (ComplexShape.up ℕ).Rel 2 3 from rfl)]
  change K.d 2 3 ≫ 0 + s.reverseOne ≫ K.d 1 2 = _
  rw [comp_zero, zero_add]

private lemma boundaryProjection_succ (n : ℕ) :
    s.boundaryProjection.f (n + 3) = 0 := by
  change (Homotopy.nullHomotopicMap s.reverse).f (n + 3) = 0
  rw [Homotopy.nullHomotopicMap_f (show (ComplexShape.up ℕ).Rel (n + 2) (n + 3) from rfl)
    (show (ComplexShape.up ℕ).Rel (n + 3) (n + 4) from rfl)]
  change K.d (n + 3) (n + 4) ≫ 0 + 0 ≫ K.d (n + 2) (n + 3) = 0
  simp

private lemma boundaryProjection_idempotent :
    s.boundaryProjection ≫ s.boundaryProjection = s.boundaryProjection := by
  apply HomologicalComplex.hom_ext
  intro n
  rw [HomologicalComplex.comp_f]
  rcases n with _ | _ | _ | n
  · rw [boundaryProjection_zero, Category.id_comp]
  · rw [boundaryProjection_one]
    simp only [comp_add, add_comp, Category.assoc, s.one_retraction]
    have h₁ : K.d 1 2 ≫ s.reverseOne ≫ s.reverseZero ≫ K.d 0 1 = 0 := by
      rw [← Category.assoc s.reverseOne, s.reverse_comp_zero, zero_comp, comp_zero]
    have h₂ : s.reverseZero ≫ K.d 0 1 ≫ K.d 1 2 ≫ s.reverseOne = 0 := by
      rw [← Category.assoc (K.d 0 1), HomologicalComplex.d_comp_d, zero_comp, comp_zero]
    have h₃ : s.reverseZero ≫ K.d 0 1 ≫ s.reverseZero ≫ K.d 0 1 =
        s.reverseZero ≫ K.d 0 1 := by
      rw [← Category.assoc (K.d 0 1), s.zero_retraction, Category.id_comp]
    rw [h₁, h₂, h₃, add_zero]
    exact congrArg (fun e => K.d 1 2 ≫ s.reverseOne + e) (zero_add _)
  · rw [boundaryProjection_two]
    calc
      (s.reverseOne ≫ K.d 1 2) ≫ (s.reverseOne ≫ K.d 1 2) =
          (s.reverseOne ≫ K.d 1 2 ≫ s.reverseOne) ≫ K.d 1 2 := by simp only [Category.assoc]
      _ = _ := by rw [s.one_retraction]
  · rw [boundaryProjection_succ, zero_comp]

private def projection : K ⟶ K :=
  𝟙 _ - s.boundaryProjection

private lemma projection_idempotent : s.projection ≫ s.projection = s.projection :=
  CategoryTheory.Idempotents.idem_of_id_sub_idem _ s.boundaryProjection_idempotent

private lemma projection_zero : s.projection.f 0 = 0 := by
  rw [projection, HomologicalComplex.sub_f_apply, HomologicalComplex.id_f,
    boundaryProjection_zero, sub_self]

private lemma projection_one_d : s.projection.f 1 ≫ K.d 1 2 = 0 := by
  rw [projection, HomologicalComplex.sub_f_apply, HomologicalComplex.id_f,
    boundaryProjection_one]
  simp only [sub_comp, Category.id_comp, add_comp, Category.assoc,
    s.one_section, HomologicalComplex.d_comp_d, comp_zero, add_zero, sub_self]

private def identityToProjection : Homotopy (𝟙 K) s.projection := by
  refine Homotopy.equivSubZero.symm ?_
  rw [projection, sub_sub_cancel]
  exact Homotopy.nullHomotopy s.reverse s.reverse_shape

/-- A homotopy model whose first term is zero and whose first differential
from degree one is zero. -/
structure Reduction (K : CochainComplex C ℕ) where
  complex : CochainComplex C ℕ
  equivalence : HomotopyEquiv complex K
  degreeZero : IsZero (complex.X 0)
  degreeOneDifferential : complex.d 1 2 = 0

include s in
/-- Splitting the two boundary pieces gives the low-degree homotopy model. -/
theorem nonempty_reduction : Nonempty (Reduction K) := by
  obtain ⟨L, i, p, hip, hpi⟩ :=
    IsIdempotentComplete.idempotents_split K s.projection s.projection_idempotent
  have hi (n : ℕ) : i.f n ≫ p.f n = 𝟙 _ :=
    congrArg (fun f : L ⟶ L => f.f n) hip
  have hp (n : ℕ) : p.f n ≫ i.f n = s.projection.f n :=
    congrArg (fun f : K ⟶ K => f.f n) hpi
  have hid (n : ℕ) : i.f n ≫ s.projection.f n = i.f n := by
    rw [← hp, ← Category.assoc, hi, Category.id_comp]
  refine ⟨⟨L, ⟨i, p, Homotopy.ofEq hip, ?_⟩, ?_, ?_⟩⟩
  · rw [hpi]
    exact s.identityToProjection.symm
  · apply (IsZero.iff_id_eq_zero (L.X 0)).mpr
    have hzero : i.f 0 = 0 := by
      rw [← hid 0, s.projection_zero, comp_zero]
    rw [← hi 0, hzero, zero_comp]
  · have hz : L.d 1 2 ≫ i.f 2 = 0 := by
      rw [← i.comm 1 2, ← hid 1, Category.assoc, s.projection_one_d, comp_zero]
    rw [← Category.comp_id (L.d 1 2), ← hi 2, ← Category.assoc, hz, zero_comp]

end LowDegreeCochainSplitting

end Langlands.Cohomology.ModuleComplex
