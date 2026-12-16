import Langlands.Endoscopy.Nonstandard.AnnihilatorIndex
import Langlands.Endoscopy.Nonstandard.AnnihilatorIndexProof
import Langlands.Endoscopy.Nonstandard.AnnihilatorQuotient
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # The common saturation and its annihilator -/

namespace Langlands.Endoscopy.Nonstandard

variable {X : Type*} [AddCommGroup X]

/-- The multiplier one witnesses membership in the saturation. -/
theorem le_latticeSaturation (S : AddSubgroup X) : S ≤ latticeSaturation S := by
  intro x hx
  exact ⟨1, Nat.one_pos, by simpa only [one_smul] using hx⟩

/-- Multiplication by the positive relative index takes `B` into `A`, so the saturation
of `B` lies in that of `A`. -/
theorem latticeSaturation_le_of_isFiniteRelIndex {A B : AddSubgroup X}
    (h : A.IsFiniteRelIndex B) : latticeSaturation B ≤ latticeSaturation A := by
  rintro x ⟨n, hn, hx⟩
  refine ⟨A.relIndex B * n, Nat.mul_pos (Nat.pos_of_ne_zero h.relIndex_ne_zero) hn, ?_⟩
  rw [mul_smul]
  exact A.nsmul_relIndex_mem hx

/-- The quotient of the saturation by `S` is finitely generated and torsion. -/
theorem isFiniteRelIndex_latticeSaturation [Module.Finite ℤ X] (S : AddSubgroup X) :
    S.IsFiniteRelIndex (latticeSaturation S) := by
  let T := latticeSaturation S
  have : AddGroup.FG T := Module.Finite.iff_addGroup_fg.mp
    (Module.Finite.of_injective T.subtype.toIntLinearMap Subtype.val_injective)
  rw [AddSubgroup.isFiniteRelIndex_iff_finiteIndex, AddSubgroup.finiteIndex_iff_finite_quotient]
  apply AddCommGroup.finite_of_fg_isAddTorsion
  intro q
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨n, hn, hx⟩ := x.property
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, ?_⟩
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  exact hx

/-- The common saturation gives a common finite-index subgroup of the two annihilators
and realizes the reversed relative index in Waldspurger's corrected formula. -/
theorem annihilatorSaturation (X : Type*) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] :
    AnnihilatorSaturationStatement X := by
  intro S₁ S₂ h T D
  have he : T = latticeSaturation S₂ := le_antisymm
    (latticeSaturation_le_of_isFiniteRelIndex h.2) (latticeSaturation_le_of_isFiniteRelIndex h.1)
  have h₁ : S₁ ≤ T := le_latticeSaturation S₁
  have h₂ : S₂ ≤ T := he.symm ▸ le_latticeSaturation S₂
  have f₁ : S₁.IsFiniteRelIndex T := isFiniteRelIndex_latticeSaturation S₁
  have f₂ : S₂.IsFiniteRelIndex T := he.symm ▸ isFiniteRelIndex_latticeSaturation S₂
  obtain ⟨d₁, fd₁, _, k₁, q₁⟩ := annihilatorQuotient X S₁ T h₁ f₁
  obtain ⟨d₂, fd₂, _, k₂, q₂⟩ := annihilatorQuotient X S₂ T h₂ f₂
  exact ⟨he, h₁, h₂, f₁, f₂, d₁, d₂, fd₁, fd₂, k₁.trans q₁, k₂.trans q₂,
    annihilatorIndex X S₁ S₂ h D d₁ d₂ fd₁ fd₂⟩

end Langlands.Endoscopy.Nonstandard
