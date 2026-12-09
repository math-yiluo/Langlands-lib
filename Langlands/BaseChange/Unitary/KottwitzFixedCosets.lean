import Langlands.BaseChange.Unitary.KottwitzFixedCosetsStatement
import Mathlib.Tactic.Group

/-! Lang surjectivity gives a fixed representative in each fixed coset. -/

namespace Langlands.BaseChange.Unitary

open Langlands.GroupTheory

universe u

variable {A : Type u} [Group A]

/-- If the restricted Lang map is surjective, every fixed coset has a fixed representative. -/
theorem fixedCosets_eq_range (τ : MulAut A) (L : Subgroup A) (h : ∀ x, τ x ∈ L ↔ x ∈ L)
    (hlang : LangSurjective (restrictAut τ L h)) :
    {q | cosetAut τ L h q = q} = Set.range (cosetEmbedding L (fixedSubgroup τ)) := by
  ext q
  refine QuotientGroup.induction_on q fun x => ?_
  constructor
  · intro hx
    have hxL : x⁻¹ * τ x ∈ L := QuotientGroup.eq.mp hx.symm
    let k : L := ⟨x⁻¹ * τ x, hxL⟩
    obtain ⟨y, hy⟩ := hlang k
    have hy' : (y : A)⁻¹ * τ y = x⁻¹ * τ x := congrArg Subtype.val hy
    have hfixed : τ (x * (y : A)⁻¹) = x * (y : A)⁻¹ := by
      rw [map_mul, map_inv, show τ x = x * ((y : A)⁻¹ * τ y) by rw [hy']; group]
      group
    refine ⟨QuotientGroup.mk (⟨x * (y : A)⁻¹, hfixed⟩ : fixedSubgroup τ), ?_⟩
    rw [cosetEmbedding_mk, QuotientGroup.eq]
    change (x * (y : A)⁻¹)⁻¹ * x ∈ L
    rw [show (x * (y : A)⁻¹)⁻¹ * x = y by group]
    exact y.property
  · rintro ⟨z, hz⟩
    change cosetAut τ L h (QuotientGroup.mk x) = QuotientGroup.mk x
    rw [← hz]
    refine QuotientGroup.induction_on z fun g => ?_
    rw [cosetEmbedding_mk, cosetAut_mk, (mem_fixedSubgroup τ _).mp g.property]

/-- The `σ`- and `σ^l`-fixed cosets are precisely the two embedded coset spaces. -/
theorem fixedCosets_eq : KottwitzFixedCosetsStatement.{u} := by
  intro A _ D
  exact ⟨fixedCosets_eq_range _ _ _ D.lang, fixedCosets_eq_range _ _ _ D.langPow⟩

end Langlands.BaseChange.Unitary
