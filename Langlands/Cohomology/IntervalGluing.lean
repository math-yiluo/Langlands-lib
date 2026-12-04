import Langlands.Cohomology.TopologicalDerivedSections
import Langlands.Sheaf.TopologicalLocalExactness
import Mathlib.Topology.Sheaves.Flasque
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # Gluing coboundaries of complexes of flasque module sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

set_option autoImplicit false

universe u

namespace Langlands.Cohomology.IntervalGluing

variable {T : TopCat.{u}} {R : Type u} [CommRing R]
  (K : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) T) ℕ)

/-- The differential of a complex of sheaves on sections over an open set. -/
abbrev dsec (n : ℕ) (W : Opens T) : (K.X n).obj.obj (op W) ⟶ (K.X (n + 1)).obj.obj (op W) :=
  (K.d n (n + 1)).hom.app (op W)

/-- Restriction of sections of a term of the complex to a smaller open set. -/
abbrev rsec (n : ℕ) {W W' : Opens T} (h : W' ≤ W) :
    (K.X n).obj.obj (op W) ⟶ (K.X n).obj.obj (op W') :=
  (K.X n).obj.map (homOfLE h).op

theorem dsec_rsec (n : ℕ) {W W' : Opens T} (h : W' ≤ W) (a : (K.X n).obj.obj (op W)) :
    dsec K n W' (rsec K n h a) = rsec K (n + 1) h (dsec K n W a) :=
  NatTrans.naturality_apply (K.d n (n + 1)).hom (homOfLE h).op a

theorem dsec_dsec (n : ℕ) (W : Opens T) (a : (K.X n).obj.obj (op W)) :
    dsec K (n + 1) W (dsec K n W a) = 0 := by
  change ((K.d n (n + 1) ≫ K.d (n + 1) (n + 1 + 1)).hom.app (op W)) a = 0
  rw [K.d_comp_d]
  rfl

theorem rsec_rsec (n : ℕ) {W W' W'' : Opens T} (h₁ : W' ≤ W) (h₂ : W'' ≤ W')
    (a : (K.X n).obj.obj (op W)) :
    rsec K n h₂ (rsec K n h₁ a) = rsec K n (h₂.trans h₁) a := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- Sections over two open sets agreeing on the intersection glue to the union. -/
theorem exists_glue₂ (n : ℕ) {A B : Opens T} (a : (K.X n).obj.obj (op A))
    (b : (K.X n).obj.obj (op B)) (h : rsec K n inf_le_left a = rsec K n inf_le_right b) :
    ∃ c : (K.X n).obj.obj (op (A ⊔ B)), rsec K n le_sup_left c = a ∧
      rsec K n le_sup_right c = b := by
  let f : Fin 2 → Opens T := ![A, B]
  let sf : (k : Fin 2) → (K.X n).obj.obj (op (f k))
    | 0 => a
    | 1 => b
  have hf : ∀ k, f k ≤ A ⊔ B := Fin.forall_fin_two.2 ⟨le_sup_left, le_sup_right⟩
  obtain ⟨c, hc, -⟩ := (K.X n).existsUnique_gluing' f (A ⊔ B) (fun k => homOfLE (hf k))
    (sup_le (le_iSup f 0) (le_iSup f 1)) sf (by
      simp only [TopCat.Presheaf.IsCompatible, Fin.forall_fin_two]
      refine ⟨⟨rfl, h⟩, ?_, rfl⟩
      have := congrArg (rsec K n (le_of_eq (inf_comm B A))) h
      rw [rsec_rsec, rsec_rsec] at this
      exact this.symm)
  exact ⟨c, hc 0, hc 1⟩

/-- Sections over a union are determined by their restrictions to the two pieces. -/
theorem eq_of_rsec_eq₂ (n : ℕ) {A B V : Opens T} (h₁ : A ≤ V) (h₂ : B ≤ V) (hV : V ≤ A ⊔ B)
    (s t : (K.X n).obj.obj (op V)) (e₁ : rsec K n h₁ s = rsec K n h₁ t)
    (e₂ : rsec K n h₂ s = rsec K n h₂ t) : s = t :=
  (K.X n).eq_of_locally_eq₂ (homOfLE h₁) (homOfLE h₂) hV s t e₁ e₂

/-- Primitives of a cocycle on two open sets that agree on the intersection glue to a
primitive on the union. -/
theorem exists_dsec_eq_of_glue (n : ℕ) {A B : Opens T} (z : (K.X (n + 1)).obj.obj (op (A ⊔ B)))
    (α : (K.X n).obj.obj (op A)) (β : (K.X n).obj.obj (op B))
    (hα : dsec K n A α = rsec K (n + 1) le_sup_left z)
    (hβ : dsec K n B β = rsec K (n + 1) le_sup_right z)
    (h : rsec K n inf_le_left α = rsec K n inf_le_right β) :
    ∃ ω : (K.X n).obj.obj (op (A ⊔ B)), dsec K n (A ⊔ B) ω = z := by
  obtain ⟨ω, hωA, hωB⟩ := exists_glue₂ K n α β h
  refine ⟨ω, eq_of_rsec_eq₂ K (n + 1) le_sup_left le_sup_right le_rfl _ _ ?_ ?_⟩
  · rw [← dsec_rsec, hωA, hα]
  · rw [← dsec_rsec, hωB, hβ]

/-- On a flasque term, a primitive can be corrected by the coboundary of any section on a
smaller open set, without changing its coboundary. -/
theorem exists_correction (n : ℕ) (hfl : (K.X n).IsFlasque) {A C : Opens T} (hC : C ≤ A)
    (α : (K.X (n + 1)).obj.obj (op A)) (γ : (K.X n).obj.obj (op C)) :
    ∃ α' : (K.X (n + 1)).obj.obj (op A), dsec K (n + 1) A α' = dsec K (n + 1) A α ∧
      rsec K (n + 1) hC α' = rsec K (n + 1) hC α - dsec K n C γ := by
  have hs : Function.Surjective (rsec K n hC) :=
    (ModuleCat.epi_iff_surjective _).1 (hfl.epi (homOfLE hC).op)
  obtain ⟨γ', hγ'⟩ := hs γ
  refine ⟨α - dsec K n A γ', ?_, ?_⟩
  · rw [map_sub, dsec_dsec, sub_zero]
  · rw [map_sub, ← dsec_rsec, hγ']

end Langlands.Cohomology.IntervalGluing
