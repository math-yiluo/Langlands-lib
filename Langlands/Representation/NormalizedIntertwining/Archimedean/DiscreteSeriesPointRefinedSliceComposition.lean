import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointRefinedSliceRange
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointRefinedQuotientImage

/-! # Comparison of ranges of blockwise composites on compact slices -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric LeviTensor
open private tensorOp_comp_on_leviSpan from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointRefinedQuotientImage

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}
  {R₁ R₂ R₃ R₄ : BlockRefinement B}
  {δ₁ : ∀ i, Blocks F (R₁ i)} {δ₂ : ∀ i, Blocks F (R₂ i)}
  {δ₃ : ∀ i, Blocks F (R₃ i)} {δ₄ : ∀ i, Blocks F (R₄ i)}
  {v₁ : ∀ i, Fin (R₁ i).length → ℂ} {v₂ : ∀ i, Fin (R₂ i).length → ℂ}
  {v₃ : ∀ i, Fin (R₃ i).length → ℂ} {v₄ : ∀ i, Fin (R₄ i).length → ℂ}
  {s : Fin B.length → ℂ}

/-- The fine induced module for inner data with one common outer parameter per coarse block. -/
abbrev RefinedInducedModule (δ : ∀ i, Blocks F (R₁ i))
    (v : ∀ i, Fin (R₁ i).length → ℂ) (s : Fin B.length → ℂ) :=
  inducedKFinite (flattenedBlocks δ) (complexRefinedParameter B R₁ v s)

/-- A fine linear map acts on coarse compact slices by the given inner intertwiners. -/
def IsRefinedSliceAction (M : ∀ i, RefinedInnerIntertwiner δ₁ δ₂ v₁ v₂ i)
    (A : RefinedInducedModule δ₁ v₁ s →ₗ[ℂ] RefinedInducedModule δ₂ v₂ s) : Prop :=
  ∀ f (k : unitaryCompact F N), slice B s (A f).val k.val =
    tensorOp (extendRefinedInnerIntertwiner M) (slice B s f.val k.val)

private theorem IsRefinedSliceAction.comp
    (κi : ∀ i, CompactFactor F (B.size i))
    (hδ : ∀ i j, IsAdmissibleGKModule ((δ₁ i) j).gkRep)
    {L : ∀ i, RefinedInnerIntertwiner δ₁ δ₂ v₁ v₂ i}
    {M : ∀ i, RefinedInnerIntertwiner δ₂ δ₃ v₂ v₃ i}
    {A : RefinedInducedModule δ₁ v₁ s →ₗ[ℂ] RefinedInducedModule δ₂ v₂ s}
    {D : RefinedInducedModule δ₂ v₂ s →ₗ[ℂ] RefinedInducedModule δ₃ v₃ s}
    (hA : IsRefinedSliceAction L A) (hD : IsRefinedSliceAction M D) :
    IsRefinedSliceAction
      (fun i => HarishChandraPair.coefficientIntertwinersComp (L i) (M i)) (D.comp A) := by
  intro f k
  change slice B s (D (A f)).val k.val = _
  rw [hD, hA]
  have hf := complexGroupedCompactSlices δ₁ s v₁ κi hδ f k
  rw [← tensorOp_comp_on_leviSpan _ _ hf]
  apply tensorOp_eq_of_eqOn _ hf
  intro i w hw
  let u := (L i).val ⟨w, hw⟩
  change extendRefinedInnerIntertwiner M i (extendRefinedInnerIntertwiner L i w) =
    extendRefinedInnerIntertwiner
      (fun i => HarishChandraPair.coefficientIntertwinersComp (L i) (M i)) i w
  have hL : extendRefinedInnerIntertwiner L i w = u.val := extendLinear_apply_of_mem _ _ hw
  have hM : extendRefinedInnerIntertwiner M i u.val = ((M i).val u).val :=
    extendLinear_apply_of_mem _ _ u.property
  rw [hL, hM, extendRefinedInnerIntertwiner, extendLinear_apply_of_mem _ _ hw]
  rfl

/-- Equality of the inner ranges as scalar function spaces implies equality of the fine ranges
of a composite and a comparison map with the same target. -/
def RefinedSliceCompositionRangeFor (F : Type) [RCLike F] : Prop :=
  ∀ (N : ℕ) (B : BlockShape N) (R₁ R₂ R₃ R₄ : BlockRefinement B)
    (_κ : CompactFactor F N) (_κi : ∀ i, CompactFactor F (B.size i))
    (δ₁ : ∀ i, Blocks F (R₁ i)) (δ₂ : ∀ i, Blocks F (R₂ i))
    (δ₃ : ∀ i, Blocks F (R₃ i)) (δ₄ : ∀ i, Blocks F (R₄ i))
    (v₁ : ∀ i, Fin (R₁ i).length → ℂ) (v₂ : ∀ i, Fin (R₂ i).length → ℂ)
    (v₃ : ∀ i, Fin (R₃ i).length → ℂ) (v₄ : ∀ i, Fin (R₄ i).length → ℂ),
    (∀ i j, IsAdmissibleGKModule ((δ₁ i) j).gkRep) →
    (∀ i j, IsAdmissibleGKModule ((δ₃ i) j).gkRep) →
    (∀ i j, IsAdmissibleGKModule ((δ₄ i) j).gkRep) →
    ∀ (s : Fin B.length → ℂ)
      (L : ∀ i, RefinedInnerIntertwiner δ₁ δ₂ v₁ v₂ i)
      (M : ∀ i, RefinedInnerIntertwiner δ₂ δ₃ v₂ v₃ i)
      (Q : ∀ i, RefinedInnerIntertwiner δ₄ δ₃ v₄ v₃ i)
      (A : RefinedInducedModule δ₁ v₁ s →ₗ[ℂ] RefinedInducedModule δ₂ v₂ s)
      (D : RefinedInducedModule δ₂ v₂ s →ₗ[ℂ] RefinedInducedModule δ₃ v₃ s)
      (T : RefinedInducedModule δ₄ v₄ s →ₗ[ℂ] RefinedInducedModule δ₃ v₃ s),
      IsRefinedSliceAction L A → IsRefinedSliceAction M D → IsRefinedSliceAction Q T →
      (∀ i, refinedInnerFunctionRange (fun i => HarishChandraPair.coefficientIntertwinersComp
        (L i) (M i)) i = refinedInnerFunctionRange Q i) →
      LinearMap.range (D.comp A) = LinearMap.range T

private theorem refinedSliceCompositionRangeFor_of_range (hR : RefinedSliceRangeFor F) :
    RefinedSliceCompositionRangeFor F := by
  intro N B R₁ R₂ R₃ R₄ κ κi δ₁ δ₂ δ₃ δ₄ v₁ v₂ v₃ v₄ hδ₁ hδ₃ hδ₄
    s L M Q A D T hA hD hT hInner
  let P (i : Fin B.length) := HarishChandraPair.coefficientIntertwinersComp (L i) (M i)
  have hP : IsRefinedSliceAction P (D.comp A) := IsRefinedSliceAction.comp κi hδ₁ hA hD
  ext g
  rw [hR N B R₁ R₃ κ κi δ₁ δ₃ v₁ v₃ hδ₁ hδ₃ s P (D.comp A) hP,
    hR N B R₄ R₃ κ κi δ₄ δ₃ v₄ v₃ hδ₄ hδ₃ s Q T hT]
  have he : refinedInnerFunctionRange P = refinedInnerFunctionRange Q := funext hInner
  rw [he]

/-- The composition range comparison over both archimedean fields. -/
def RefinedSliceCompositionRangeStatement : Prop :=
  RefinedSliceCompositionRangeFor ℝ ∧ RefinedSliceCompositionRangeFor ℂ

theorem refinedSliceCompositionRange : RefinedSliceCompositionRangeStatement :=
  ⟨refinedSliceCompositionRangeFor_of_range refinedSliceRange.1,
    refinedSliceCompositionRangeFor_of_range refinedSliceRange.2⟩

end Langlands.NormalizedIntertwining.Archimedean
