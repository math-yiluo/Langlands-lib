import Langlands.Endoscopy.Weighted.TameInertiaCriterion
import Langlands.Galois.Local.SeparableUnramifiedArithmeticProof

/-! # The unramified coordinate detects absolute inertia -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open LocalGalois LocalGalois.Separable IsLocalRing

section
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F
local instance : Finite (ResidueField (baseIntegers F)) := localResidue_finite F

private theorem inertia_of_unramified_residues (g : Gal(SeparableClosure F/F))
    (h : ∀ x : fixedFieldIntegers F, ∃ y : fixedFieldIntegers F,
      g (fixedFieldToSepClosure F x.val) = fixedFieldToSepClosure F y.val ∧
      residue _ y = residue _ x) : g ∈ separableInertia F := by
  apply mem_separableInertia_of_forall_teichSet F g
  rintro t ⟨m, hm, ht⟩
  let a : sepClosureIntegers F :=
    ⟨t, mem_integers_of_pow_eq_one F (teichOrder_ne_zero F hm) ht⟩
  have ha : a ^ (Nat.card (ResidueField (baseIntegers F)) ^ m - 1) = 1 :=
    Subtype.ext ht
  let x : fixedFieldIntegers F :=
    ⟨⟨t, mem_inertiaFixedField_of_pow_eq_one F hm a ha⟩, a.property⟩
  obtain ⟨y, he, hr⟩ := h x
  change g t = _ at he
  have hy : fixedFieldIntegerInclusion F y ^
      (Nat.card (ResidueField (baseIntegers F)) ^ m - 1) = 1 := by
    apply Subtype.ext
    change fixedFieldToSepClosure F y.val ^ _ = (1 : SeparableClosure F)
    rw [← he, ← map_pow, ht, map_one]
  have hxy : fixedFieldIntegerInclusion F y = a := by
    apply eq_of_pow_eq_one_of_sub_mem (teichOrder_isUnit F hm) hy ha
    change fixedFieldIntegerInclusion F y - a ∈ maximalIdeal (sepClosureIntegers F)
    rw [← residue_eq_zero_iff, map_sub]
    exact sub_eq_zero.mpr (congrArg (fixedFieldResidueInclusion F) hr)
  exact he.trans (congrArg Subtype.val hxy)

end

theorem tameInertiaCriterion {k : Type*} [Field k] [Finite k] {F : Type*} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} (B : TameFrame A) (τ : TameOperator k)
    (g : Gal(SeparableClosure F/F)) (σ : Gal(B.tameField/F)) :
    TameInertiaCriterionStatement B τ g σ := by
  intro hτ hg
  have hr (x : fixedFieldIntegers F) : ∃ y : fixedFieldIntegers F,
      g (fixedFieldToSepClosure F x.val) = fixedFieldToSepClosure F y.val ∧
      B.residue (residue _ y) = τ.gamma (B.residue (residue _ x)) := by
    obtain ⟨y, hy, he⟩ := hτ.1 x
    exact ⟨y, (hg (B.fromUnramified x.val)).trans (congrArg Subtype.val hy), he⟩
  refine ⟨hr, ?_, ?_⟩
  · intro hi
    ext z
    obtain ⟨r, rfl⟩ := B.residue.surjective z
    obtain ⟨x, rfl⟩ := residue_surjective r
    obtain ⟨y, hy, he⟩ := hr x
    have hxy : x = y := Subtype.ext (Subtype.ext
      (((mem_inertiaFixedField_iff F _).mp x.val.property g hi).symm.trans hy))
    rw [← he, hxy]
    rfl
  · intro hi
    apply inertia_of_unramified_residues F g
    intro x
    obtain ⟨y, hy, he⟩ := hr x
    rw [hi] at he
    exact ⟨y, hy, B.residue.injective he⟩

end Langlands.Endoscopy.Weighted
