import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointComplexInductionStages
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInducedBlockQuotient

/-! # Surjections under induction in stages -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric LeviTensor
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {R : BlockRefinement B}

private theorem complexStagesEquiv_intertwiner (κ : ∀ n, CompactFactor F n)
    (δ : ∀ i, Blocks F (R i)) (v : ∀ i, Fin (R i).length → ℂ)
    (hδ : ∀ i j, IsAdmissibleGKModule ((δ i) j).gkRep) (s : Fin B.length → ℂ) :
    let E := LinearEquiv.ofEq _ _
      (complexNormalizedInductionStages F N B R (κ N) (fun i => κ (B.size i)) δ v hδ s)
    E.toLinearMap ∈ HarishChandraPair.coefficientIntertwiners
      (inducedRep (complexGroupedInductionBlocks δ v) s)
      (inducedLie (complexGroupedInductionBlocks δ v) s)
      (inducedRep (flattenedBlocks δ) (complexRefinedParameter B R v s))
      (inducedLie (flattenedBlocks δ) (complexRefinedParameter B R v s)) := by
  intro E
  apply mem_coefficientIntertwiners_of_real E.toLinearMap (fun _ _ => Subtype.ext rfl)
  intro X f
  apply Subtype.ext
  change (inducedLie (complexGroupedInductionBlocks δ v) s (1 ⊗ₜ X) f).val =
    (inducedLie (flattenedBlocks δ) (complexRefinedParameter B R v s) (1 ⊗ₜ X) (E f)).val
  rw [inducedLie, inducedLie, kFiniteLie_one_tmul_apply_coe, kFiniteLie_one_tmul_apply_coe]
  rfl

/-- The outer induction carries a surjection on each grouped block to a surjection
from the flattened induction. The inner shifts can be complex. -/
def RefinementToBlockSurjectionsFor (F : Type) [RCLike F] : Prop :=
  ∀ (N : ℕ) (B : BlockShape N) (R : BlockRefinement B)
    (δ : ∀ i, Blocks F (R i)) (v : ∀ i, Fin (R i).length → ℂ)
    (J : Blocks F B) (s : Fin B.length → ℂ),
    (∀ i j, IsAdmissibleGKModule ((δ i) j).gkRep) →
    (∀ i, ∃ q : HarishChandraPair.coefficientIntertwiners
        (inducedRep (δ i) (v i)) (inducedLie (δ i) (v i)) (J i).gkRep (J i).gkLie,
      Function.Surjective q.1) →
    ∃ Q : InducedMap (flattenedBlocks δ) (complexRefinedParameter B R v s) J s,
      Function.Surjective Q.1

private theorem refinementToBlockSurjectionsFor (κ : ∀ n, CompactFactor F n)
    (hQ : InducedBlockQuotientFor F) : RefinementToBlockSurjectionsFor F := by
  intro N B R δ v J s hδ hSurj
  choose q hq using hSurj
  let E := LinearEquiv.ofEq _ _
    (complexNormalizedInductionStages F N B R (κ N) (fun i => κ (B.size i)) δ v hδ s)
  let T (i : Fin B.length) : BlockCoefficientMap (complexGroupedInductionBlocks δ v i) (J i) :=
    HarishChandraPair.coefficientIntertwinersComp
      ⟨(normalizedInductionBlockEquiv (δ i) (v i)).toLinearMap,
        normalizedInductionBlockEquiv_intertwiner (δ i) (v i)⟩ (q i)
  have hT (i : Fin B.length) : Function.Surjective (T i).1 :=
    (hq i).comp (normalizedInductionBlockEquiv (δ i) (v i)).surjective
  refine ⟨HarishChandraPair.coefficientIntertwinersComp
    ⟨E.symm.toLinearMap, symm_mem_coefficientIntertwiners E (complexStagesEquiv_intertwiner κ δ v hδ s)⟩
    (inducedBlockCoefficientMap (κ N) T s), ?_⟩
  exact (hQ N B (κ N) _ J T hT s).comp E.symm.surjective

/-- The outer induction carries surjections between inner inductions to a surjection
between the corresponding flattened inductions. -/
def RefinementSurjectionsFor (F : Type) [RCLike F] : Prop :=
  ∀ (N : ℕ) (B : BlockShape N) (R R' : BlockRefinement B)
    (δ : ∀ i, Blocks F (R i)) (δ' : ∀ i, Blocks F (R' i))
    (v : ∀ i, Fin (R i).length → ℂ) (v' : ∀ i, Fin (R' i).length → ℂ)
    (s : Fin B.length → ℂ),
    (∀ i j, IsAdmissibleGKModule ((δ i) j).gkRep) →
    (∀ i j, IsAdmissibleGKModule ((δ' i) j).gkRep) →
    (∀ i, ∃ q : InducedMap (δ i) (v i) (δ' i) (v' i), Function.Surjective q.1) →
    ∃ Q : InducedMap (flattenedBlocks δ) (complexRefinedParameter B R v s)
        (flattenedBlocks δ') (complexRefinedParameter B R' v' s),
      Function.Surjective Q.1

private theorem refinementSurjectionsFor (κ : ∀ n, CompactFactor F n)
    (hQ : RefinementToBlockSurjectionsFor F) : RefinementSurjectionsFor F := by
  intro N B R R' δ δ' v v' s hδ hδ' hSurj
  let J := complexGroupedInductionBlocks δ' v'
  let L (i : Fin B.length) := normalizedInductionBlockEquiv (δ' i) (v' i)
  have hJ (i : Fin B.length) : ∃ q : HarishChandraPair.coefficientIntertwiners
      (inducedRep (δ i) (v i)) (inducedLie (δ i) (v i)) (J i).gkRep (J i).gkLie,
      Function.Surjective q.1 := by
    obtain ⟨q, hq⟩ := hSurj i
    exact ⟨HarishChandraPair.coefficientIntertwinersComp q
      ⟨(L i).symm.toLinearMap, symm_mem_coefficientIntertwiners (L i)
        (normalizedInductionBlockEquiv_intertwiner (δ' i) (v' i))⟩, (L i).symm.surjective.comp hq⟩
  obtain ⟨A, hA⟩ := hQ N B R δ v J s hδ hJ
  let E := LinearEquiv.ofEq _ _
    (complexNormalizedInductionStages F N B R' (κ N) (fun i => κ (B.size i)) δ' v' hδ' s)
  exact ⟨HarishChandraPair.coefficientIntertwinersComp A
    ⟨E.toLinearMap, complexStagesEquiv_intertwiner κ δ' v' hδ' s⟩, E.surjective.comp hA⟩

/-- Exactness for refined inductions over the two archimedean fields. -/
def RefinementSurjectionsStatement : Prop :=
  (RefinementToBlockSurjectionsFor ℝ ∧ RefinementSurjectionsFor ℝ) ∧
    (RefinementToBlockSurjectionsFor ℂ ∧ RefinementSurjectionsFor ℂ)

theorem refinementSurjections : RefinementSurjectionsStatement :=
  let hR := refinementToBlockSurjectionsFor realCompactFactor inducedBlockQuotient.1
  let hC := refinementToBlockSurjectionsFor complexCompactFactor inducedBlockQuotient.2
  ⟨⟨hR, refinementSurjectionsFor realCompactFactor hR⟩,
    ⟨hC, refinementSurjectionsFor complexCompactFactor hC⟩⟩

end Langlands.NormalizedIntertwining.Archimedean
