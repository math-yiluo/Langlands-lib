import Langlands.Representation.Parabolic.LocalFieldFlattenedJacquetEquivalenceStatement
import Langlands.AllField.Representation.Parabolic.FlattenedJacquetQuotientProof
import Langlands.Representation.Parabolic.FlattenedJacquetComparisonProof

/-! Inverting the representative-preserving flattened Jacquet quotient map. -/

noncomputable section

namespace Langlands.AllField.Parabolic

open Langlands.GeneralLinear Langlands.Geometric Langlands.Parabolic

universe uF uV

variable {F : Type uF} [Field F] (T : LocalFieldData F) {n : ℕ}
  (B : BlockShape n) (S : BlockRefinement B)
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GeneralLinear n F) V)

private theorem flattenedClass_invariant (g : composedUnipotent F B S) (v : V) :
    (B.flatten S).jacquetMk ρ (ρ g.val v) = (B.flatten S).jacquetMk ρ v := by
  have hg : g.val ∈ (B.flatten S).unipotentSubgroup F := by
    rw [← flattenedUnipotentComparison F n B S]
    exact g.property
  apply ((B.flatten S).jacquetModuleEquiv ρ).injective
  rw [BlockShape.jacquetModuleEquiv_mk, BlockShape.jacquetModuleEquiv_mk]
  exact Jacquet.mk_apply_subgroup ρ ((B.flatten S).unipotentSubgroup F) ⟨g.val, hg⟩ v

private def outerQuotientToFlattened :
    B.JacquetModule ρ →ₗ[ℂ] (B.flatten S).JacquetModule ρ :=
  Jacquet.lift (ρ.comp (B.parabolic F).subtype) (B.unipotentRadical F)
    ((B.flatten S).jacquetMk ρ) (fun u => LinearMap.ext fun v =>
      flattenedClass_invariant B S ρ
        (radicalInPreimage F B (refinedUnipotent F B S) u) v)

private theorem outerQuotientToFlattened_mk (v : V) :
    outerQuotientToFlattened B S ρ (B.jacquetMk ρ v) = (B.flatten S).jacquetMk ρ v := rfl

private def iteratedQuotientToFlattened :
    RefinedJacquetModule B S (T.normalizedJacquet B ρ) →ₗ[ℂ]
      (B.flatten S).JacquetModule ρ :=
  Jacquet.lift (T.normalizedJacquet B ρ) (refinedUnipotent F B S)
    (outerQuotientToFlattened B S ρ) (fun u => by
      apply LinearMap.ext
      intro x
      obtain ⟨v, rfl⟩ := B.jacquetMk_surjective ρ x
      change outerQuotientToFlattened B S ρ
          (T.normalizedJacquet B ρ u.val (B.jacquetMk ρ v)) =
        outerQuotientToFlattened B S ρ (B.jacquetMk ρ v)
      rw [T.normalizedJacquet_mk_eq_inv_halfModulus,
        T.leviHalfModulus_refinedUnipotent B S u, inv_one, one_smul,
        outerQuotientToFlattened_mk, outerQuotientToFlattened_mk]
      exact flattenedClass_invariant B S ρ
        (preimageSection F B (refinedUnipotent F B S) u) v)

/-- The actual flattened-to-iterated quotient map is an equivalence and
preserves the specified representative formula. -/
theorem localFieldFlattenedJacquetEquivalence :
    LocalFieldFlattenedJacquetEquivalenceStatement.{uF, uV} := by
  intro F _ T n B S V _ _ ρ
  let f := flattenedJacquetQuotientMap T B S ρ
  let g := iteratedQuotientToFlattened T B S ρ
  let e : (B.flatten S).JacquetModule ρ ≃ₗ[ℂ]
      RefinedJacquetModule B S (T.normalizedJacquet B ρ) :=
    { __ := f.toLinearMap
      invFun := g
      left_inv := fun y => by
        obtain ⟨v, rfl⟩ := (B.flatten S).jacquetMk_surjective ρ y
        rfl
      right_inv := fun y => by
        obtain ⟨x, rfl⟩ := Jacquet.mk_surjective (T.normalizedJacquet B ρ)
          (refinedUnipotent F B S) y
        obtain ⟨v, rfl⟩ := B.jacquetMk_surjective ρ x
        rfl }
  exact ⟨⟨Representation.Equiv.mk e f.isIntertwining', fun _ => rfl⟩⟩

end Langlands.AllField.Parabolic
