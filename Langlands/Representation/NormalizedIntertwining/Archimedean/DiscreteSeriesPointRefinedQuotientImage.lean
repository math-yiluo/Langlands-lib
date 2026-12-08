import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInducedBlockQuotient
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInductionStages
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointRefinedEmbedding

/-!
# Induction of factored inner maps

Given surjective maps from inner induced modules to blocks and embeddings of
those blocks into a second collection of inner inductions, the map with their
tensor formula on compact slices has the image of the induced embedding.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric LeviTensor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {S S' : BlockRefinement B}
  {π : Blocks F B} {δ : ∀ i, Blocks F (S i)} {δ' : ∀ i, Blocks F (S' i)}
  {v : ∀ i, Fin (S i).length → ℝ} {v' : ∀ i, Fin (S' i).length → ℝ}

/-- A map from the inner induction of a refined block to a coefficient block. -/
abbrev RefinementToBlockMap (δ : ∀ i, Blocks F (S i)) (v : ∀ i, Fin (S i).length → ℝ)
    (π : Blocks F B) (i : Fin B.length) :=
  ↥(HarishChandraPair.coefficientIntertwiners (inducedRep (δ i) fun j => (v i j : ℂ))
    (inducedLie (δ i) fun j => (v i j : ℂ)) (π i).gkRep (π i).gkLie)

/-- View the inner map as a map between coarse coefficient blocks. -/
def refinementToBlockCoefficients (Q : ∀ i, RefinementToBlockMap δ v π i) (i : Fin B.length) :
    BlockCoefficientMap (groupedInductionBlocks δ v i) (π i) :=
  HarishChandraPair.coefficientIntertwinersComp
    ⟨(normalizedInductionBlockEquiv (δ i) (fun j => (v i j : ℂ))).toLinearMap,
      normalizedInductionBlockEquiv_intertwiner (δ i) (fun j => (v i j : ℂ))⟩ (Q i)

/-- The outer induction of maps from inner inductions to coefficient blocks. -/
def inducedRefinementToBlockMap (κ : CompactFactor F N) (κi : ∀ i, CompactFactor F (B.size i))
    (hδ : ∀ i j, IsAdmissibleGKModule ((δ i) j).gkRep) (Q : ∀ i, RefinementToBlockMap δ v π i)
    (s : Fin B.length → ℂ) : InducedMap (flattenedBlocks δ) (refinedParameter B S v s) π s :=
  HarishChandraPair.coefficientIntertwinersComp
    ⟨(normalizedInductionStagesEquiv κ κi δ v hδ s).symm.toLinearMap,
      symm_mem_coefficientIntertwiners _ (normalizedInductionStagesEquiv_intertwiner κ κi δ v hδ s)⟩
    (inducedBlockCoefficientMap κ (refinementToBlockCoefficients Q) s)

theorem inducedRefinementToBlockMap_slice (κ : CompactFactor F N) (κi : ∀ i, CompactFactor F (B.size i))
    (hδ : ∀ i j, IsAdmissibleGKModule ((δ i) j).gkRep) (Q : ∀ i, RefinementToBlockMap δ v π i)
    (s : Fin B.length → ℂ) (f : inducedKFinite (flattenedBlocks δ) (refinedParameter B S v s))
    (k : unitaryCompact F N) :
    slice B s ((inducedRefinementToBlockMap κ κi hδ Q s).val f).val k.val =
      tensorOp (extendBlockCoefficientMap (refinementToBlockCoefficients Q)) (slice B s f.val k.val) :=
  inducedBlockCoefficientMap_compactRestriction κ (refinementToBlockCoefficients Q) s
    ((normalizedInductionStagesEquiv κ κi δ v hδ s).symm f) k

theorem inducedRefinementToBlockMap_surjective (h : InducedBlockQuotientFor F)
    (κ : CompactFactor F N) (κi : ∀ i, CompactFactor F (B.size i))
    (hδ : ∀ i j, IsAdmissibleGKModule ((δ i) j).gkRep) (Q : ∀ i, RefinementToBlockMap δ v π i)
    (hQ : ∀ i, Function.Surjective (Q i).val) (s : Fin B.length → ℂ) :
    Function.Surjective (inducedRefinementToBlockMap κ κi hδ Q s).val := by
  have hq (i) : Function.Surjective (refinementToBlockCoefficients Q i).val :=
    (hQ i).comp (normalizedInductionBlockEquiv (δ i) (fun j => (v i j : ℂ))).surjective
  have hOuter := h N B κ (groupedInductionBlocks δ v) π (refinementToBlockCoefficients Q) hq s
  exact hOuter.comp (normalizedInductionStagesEquiv κ κi δ v hδ s).symm.surjective

private theorem tensorOp_comp_on_leviSpan
    {U : ∀ i : Fin B.length, Submodule ℂ (GeneralLinear (B.size i) F → ℂ)}
    (L M : ∀ i : Fin B.length, (GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ] (GeneralLinear (B.size i) F → ℂ))
    {f : B.Levi F → ℂ} (hf : f ∈ leviSpan U) :
    tensorOp (fun i => (M i).comp (L i)) f = tensorOp M (tensorOp L f) := by
  refine leviSpan_induction (p := fun f => tensorOp (fun i => (M i).comp (L i)) f =
    tensorOp M (tensorOp L f)) (fun w _ => ?_) ?_ (fun _ _ hp hq => ?_) (fun _ _ hp => ?_) hf
  · rw [tensorOp_prodFun, tensorOp_prodFun, tensorOp_prodFun]
    rfl
  · simp only [map_zero]
  · simp only [map_add, hp, hq]
  · simp only [map_smul, hp]

/-- A blockwise map through a family of quotient blocks has the range of their
induced embedding, when it acts by the corresponding tensor on compact slices. -/
def RefinedQuotientImageFor (F : Type) [RCLike F] : Prop :=
  ∀ (N : ℕ) (B : BlockShape N) (S S' : BlockRefinement B)
    (_κ : CompactFactor F N) (_κi : ∀ i, CompactFactor F (B.size i))
    (π : Blocks F B) (δ : ∀ i, Blocks F (S i)) (δ' : ∀ i, Blocks F (S' i))
    (v : ∀ i, Fin (S i).length → ℝ) (v' : ∀ i, Fin (S' i).length → ℝ),
    (∀ i j, IsAdmissibleGKModule ((δ i) j).gkRep) →
    (∀ i j, IsAdmissibleGKModule ((δ' i) j).gkRep) →
    ∀ (Q : ∀ i, RefinementToBlockMap δ v π i) (T : ∀ i, BlockToRefinementMap π δ' v' i),
    (∀ i, Function.Surjective (Q i).val) → (∀ i, Function.Injective (T i).val) →
    ∃ (E : ∀ s, InducedMap π s (flattenedBlocks δ') (refinedParameter B S' v' s))
      (e : CompactChart F B →ₗ[ℂ] CompactChart F (B.flatten S')),
      (∀ s, Function.Injective (E s).val) ∧
      (∀ s f, compactRestriction ((E s).val f) = e (compactRestriction f)) ∧
      ∀ (s : Fin B.length → ℂ)
        (A : InducedMap (flattenedBlocks δ) (refinedParameter B S v s)
          (flattenedBlocks δ') (refinedParameter B S' v' s)),
        (∀ f (k : unitaryCompact F N),
          slice B s (A.val f).val k.val = tensorOp (fun i => (extendBlockToRefinement T i).comp
            (extendBlockCoefficientMap (refinementToBlockCoefficients Q) i)) (slice B s f.val k.val)) →
        LinearMap.range A.val = LinearMap.range (E s).val

theorem refinedQuotientImageFor_of_quotient (h : InducedBlockQuotientFor F) : RefinedQuotientImageFor F := by
  intro N B S S' κ κi π δ δ' v v' hδ hδ' Q T hQ hT
  obtain ⟨E, e, hi, he, hs⟩ := refinedInducedEmbedding F N B S' κ π δ' v' T hT
  refine ⟨E, e, hi, he, fun s A hA => ?_⟩
  let U := inducedRefinementToBlockMap κ κi hδ Q s
  let E' := normalizedInductionStagesEquiv κ κi δ' v' hδ' s
  have hcomp (f : inducedKFinite (flattenedBlocks δ) (refinedParameter B S v s)) :
      A.val f = (E s).val (U.val f) := by
    apply E'.symm.injective
    apply compactRestriction_injective s
    funext k
    change slice B s (A.val f).val k.val = slice B s ((E s).val (U.val f)).val k.val
    rw [hA, hs, show slice B s (U.val f).val k.val = _ from
      inducedRefinementToBlockMap_slice κ κi hδ Q s f k]
    let g := (normalizedInductionStagesEquiv κ κi δ v hδ s).symm f
    exact tensorOp_comp_on_leviSpan _ _
      ((kFiniteLeviProduct_eq_leviSpan (groupedInductionBlocks δ v)).le (slice_mem_kFiniteLeviProduct g k))
  have hsurj := inducedRefinementToBlockMap_surjective h κ κi hδ Q hQ s
  ext w
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨U.val f, (hcomp f).symm⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨f, hf⟩ := hsurj g
    exact ⟨f, (hcomp f).trans (congrArg (E s).val hf)⟩

/-- Image of a factored blockwise map over the real or complex field. -/
def RefinedQuotientImageStatement : Prop := RefinedQuotientImageFor ℝ ∧ RefinedQuotientImageFor ℂ

theorem refinedQuotientImage : RefinedQuotientImageStatement :=
  ⟨refinedQuotientImageFor_of_quotient inducedBlockQuotient.1,
    refinedQuotientImageFor_of_quotient inducedBlockQuotient.2⟩

end Langlands.NormalizedIntertwining.Archimedean
