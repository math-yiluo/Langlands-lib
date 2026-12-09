import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointComplexInductionStages
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointCompactQuotients

/-! # Range of an intertwiner acting by a tensor on coarse compact slices -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric LeviTensor
open private extendBlockMap extendBlockMap_apply from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointCompactQuotients

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {R R' : BlockRefinement B}
  {δ : ∀ i, Blocks F (R i)} {δ' : ∀ i, Blocks F (R' i)}
  {v : ∀ i, Fin (R i).length → ℂ} {v' : ∀ i, Fin (R' i).length → ℂ}

/-- An intertwiner between the two inner normalized inductions of one coarse block. -/
abbrev RefinedInnerIntertwiner (δ : ∀ i, Blocks F (R i)) (δ' : ∀ i, Blocks F (R' i))
    (v : ∀ i, Fin (R i).length → ℂ) (v' : ∀ i, Fin (R' i).length → ℂ) (i : Fin B.length) :=
  InducedMap (δ i) (v i) (δ' i) (v' i)

/-- Extend an inner intertwiner to the scalar function space of the coarse block. -/
def extendRefinedInnerIntertwiner (M : ∀ i, RefinedInnerIntertwiner δ δ' v v' i) (i : Fin B.length) :
    (GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ] (GeneralLinear (B.size i) F → ℂ) :=
  extendLinear (inducedKFinite (δ i) (v i)) ((inducedKFinite (δ' i) (v' i)).subtype.comp (M i).val)

/-- The inner range as a submodule of scalar functions on the coarse block. -/
def refinedInnerFunctionRange (M : ∀ i, RefinedInnerIntertwiner δ δ' v v' i) (i : Fin B.length) :
    Submodule ℂ (GeneralLinear (B.size i) F → ℂ) :=
  LinearMap.range ((inducedKFinite (δ' i) (v' i)).subtype.comp (M i).val)

/-- For a map acting by the tensor of inner intertwiners on compact slices,
its range is characterized by those slices lying in the span of the inner ranges. -/
def RefinedSliceRangeFor (F : Type) [RCLike F] : Prop :=
  ∀ (N : ℕ) (B : BlockShape N) (R R' : BlockRefinement B)
    (_κ : CompactFactor F N) (_κi : ∀ i, CompactFactor F (B.size i))
    (δ : ∀ i, Blocks F (R i)) (δ' : ∀ i, Blocks F (R' i))
    (v : ∀ i, Fin (R i).length → ℂ) (v' : ∀ i, Fin (R' i).length → ℂ),
    (∀ i j, IsAdmissibleGKModule ((δ i) j).gkRep) →
    (∀ i j, IsAdmissibleGKModule ((δ' i) j).gkRep) →
    ∀ (s : Fin B.length → ℂ) (M : ∀ i, RefinedInnerIntertwiner δ δ' v v' i)
      (A : inducedKFinite (flattenedBlocks δ) (complexRefinedParameter B R v s) →ₗ[ℂ]
        inducedKFinite (flattenedBlocks δ') (complexRefinedParameter B R' v' s)),
      (∀ f (k : unitaryCompact F N), slice B s (A f).val k.val =
        tensorOp (extendRefinedInnerIntertwiner M) (slice B s f.val k.val)) →
      ∀ g, g ∈ LinearMap.range A ↔
        ∀ k : unitaryCompact F N, slice B s g.val k.val ∈ leviSpan (refinedInnerFunctionRange M)

set_option maxHeartbeats 4200000 in
private theorem refinedSliceRangeFor_of_compact (hR : CompactInducedRangeFor F) : RefinedSliceRangeFor F := by
  intro N B R R' κ κi δ δ' v v' hδ hδ' s M A hA f
  constructor
  · rintro ⟨g, rfl⟩ k
    rw [hA]
    refine tensorOp_mem (fun i w hw => ?_) (complexGroupedCompactSlices δ s v κi hδ g k)
    exact ⟨⟨w, hw⟩, (extendLinear_apply_of_mem _ _ hw).symm⟩
  intro hf
  let π := complexGroupedInductionBlocks δ v
  let π' := complexGroupedInductionBlocks δ' v'
  let E := LinearEquiv.ofEq _ _ (complexNormalizedInductionStages F N B R κ κi δ v hδ s)
  let E' := LinearEquiv.ofEq _ _ (complexNormalizedInductionStages F N B R' κ κi δ' v' hδ' s)
  let Li (i : Fin B.length) := normalizedInductionBlockEquiv (δ i) (v i)
  let Li' (i : Fin B.length) := normalizedInductionBlockEquiv (δ' i) (v' i)
  let T (i : Fin B.length) := HarishChandraPair.coefficientIntertwinersComp
    (HarishChandraPair.coefficientIntertwinersComp
      ⟨(Li i).toLinearMap, normalizedInductionBlockEquiv_intertwiner (δ i) (v i)⟩ (M i))
    ⟨(Li' i).symm.toLinearMap, symm_mem_coefficientIntertwiners (Li' i)
      (normalizedInductionBlockEquiv_intertwiner (δ' i) (v' i))⟩
  let q (i : Fin B.length) : (π i).gkRep.IntertwiningMap (π' i).gkRep :=
    (T i).val.intertwiningMap_of_isIntertwiningMap _ _
      (HarishChandraPair.mem_coefficientIntertwiners.mp (T i).property).1
  have hLocal (i : Fin B.length) (w : GeneralLinear (B.size i) F → ℂ)
      (hw : w ∈ inducedKFinite (δ i) (v i)) :
      extendBlockMap q i w = extendRefinedInnerIntertwiner M i w := by
    let b := (Li i).symm ⟨w, hw⟩
    change extendBlockMap q i b.val = extendRefinedInnerIntertwiner M i w
    rw [extendBlockMap_apply, extendRefinedInnerIntertwiner, extendLinear_apply_of_mem _ _ hw]
    change ((M i).val (Li i b)).val = ((M i).val ⟨w, hw⟩).val
    rw [LinearEquiv.apply_symm_apply]
  have hLift (φ : B.Levi F → ℂ) (hφ : φ ∈ leviSpan (refinedInnerFunctionRange M)) :
      ∃ ψ ∈ leviSpan (fun i => (π i).KFinite), tensorOp (extendBlockMap q) ψ = φ := by
    let L := tensorOp (extendBlockMap q)
    refine leviSpan_induction (p := fun φ => ∃ ψ ∈ leviSpan (fun i => (π i).KFinite), L ψ = φ)
      (fun z hz => ?_) ⟨0, Submodule.zero_mem _, map_zero L⟩ ?_ ?_ hφ
    · choose x hx using fun i => hz i
      let x' (i : Fin B.length) := (Li i).symm (x i)
      refine ⟨prodFun fun i => (x' i).val, prodFun_mem_leviSpan fun i => (x' i).property, ?_⟩
      change tensorOp (extendBlockMap q) (prodFun fun i => (x' i).val) = prodFun z
      rw [tensorOp_prodFun]
      congr 1
      funext i
      change extendBlockMap q i (x i).val = z i
      rw [hLocal i _ (x i).property, extendRefinedInnerIntertwiner, extendLinear_apply]
      exact hx i
    · rintro a b ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact ⟨x + y, Submodule.add_mem _ hx hy, map_add L x y⟩
    · rintro c a ⟨x, hx, rfl⟩
      exact ⟨c • x, Submodule.smul_mem _ c hx, map_smul L c x⟩
  have hpoint (k : unitaryCompact F N) :
      (compactRestrictionToCoindV π' s (E'.symm f)).val k ∈
        LinearMap.range (compactLeviTensorMap q).toLinearMap := by
    obtain ⟨ψ, hψ, he⟩ := hLift _ (hf k)
    refine ⟨⟨ψ, (kFiniteLeviProduct_eq_leviSpan π).ge hψ⟩, Subtype.ext ?_⟩
    exact he
  obtain ⟨g, hg⟩ := hR N B π π' s s (compactLeviTensorMap q) (E'.symm f) hpoint
  refine ⟨E g, E'.symm.injective (compactRestriction_injective s ?_)⟩
  funext k
  change slice B s (A (E g)).val k.val = slice B s f.val k.val
  rw [hA]
  have hspan := complexGroupedCompactSlices δ s v κi hδ (E g) k
  rw [← tensorOp_eq_of_eqOn hLocal hspan]
  exact congrArg (fun y => (y.val k).val) hg

/-- The refined compact slice range criterion over both archimedean fields. -/
def RefinedSliceRangeStatement : Prop := RefinedSliceRangeFor ℝ ∧ RefinedSliceRangeFor ℂ

theorem refinedSliceRange : RefinedSliceRangeStatement :=
  ⟨refinedSliceRangeFor_of_compact compactInducedRange.1,
    refinedSliceRangeFor_of_compact compactInducedRange.2⟩

end Langlands.NormalizedIntertwining.Archimedean
