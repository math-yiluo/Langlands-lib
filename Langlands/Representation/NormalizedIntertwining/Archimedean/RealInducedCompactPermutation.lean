import Langlands.Representation.NormalizedIntertwining.Archimedean.CocyclePresentations
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedCocycleProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedPresentationExistence
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealUnnormalizedPresentationExistence
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesHolomorphyReductionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactParameterTransport

/-! # Compact equivalence for arbitrary real block permutations -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
attribute [local instance 100] LieRing.ofAssociativeRing

variable {N : ℕ} {B : BlockShape N} {π : Blocks ℝ B}

private theorem generic_permutation (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    (σ : Equiv.Perm (Fin B.length)) :
    ∃ (x : Fin B.length → ℂ) (A : InducedMap π x (permutedBlocks σ π) (permutedParameter σ x)),
      Function.Bijective A.val := by
  have h := realUnnormalizedPresentationExistence
  obtain ⟨P,hP⟩ := exists_realNormalizedPresentation h 1 hπ σ
  have hπ' (i : Fin (permutedShape B σ).length) : (permutedBlocks σ π i).IsIrreducibleAdmissible := hπ (σ⁻¹ i)
  obtain ⟨Q,hQ⟩ := exists_realNormalizedPresentation h 1 hπ' σ⁻¹
  have hπ'' (i : Fin (permutedShape (permutedShape B σ) σ⁻¹).length) :
      (permutedBlocks (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π) i).IsIrreducibleAdmissible :=
    hπ' (σ⁻¹⁻¹ i)
  obtain ⟨R,hR⟩ := exists_realNormalizedPresentation h 1 hπ'' σ⁻¹⁻¹
  have hQr := open_dense_preimage_permutedParameter σ Q.open_dense_regular
  have hRr := open_dense_preimage_permutedParameter σ
    (open_dense_preimage_permutedParameter σ⁻¹ R.open_dense_regular)
  obtain ⟨x,hx,hx',hx''⟩ := (P.open_dense_regular.2.inter_of_isOpen_left
    (hQr.2.inter_of_isOpen_left hRr.2 hQr.1) P.open_dense_regular.1).nonempty
  exact ⟨x,P.value x,normalizedValue_bijective_of_inverse normalizedCocycle.1 hπ
    (a := 1) ⟨P,hP,hx,rfl⟩ ⟨Q,hQ,hx'⟩ ⟨R,hR,hx''⟩⟩

private theorem exponent_bijective (π : Blocks ℝ B) (s t : Fin B.length → ℂ) :
    Function.Bijective (changeExponents B π s t) := by
  have h (s t : Fin B.length → ℂ) : Function.LeftInverse (changeExponents B π t s) (changeExponents B π s t) :=
    fun v => (changeExponents_trans_apply s t s v).trans (changeExponents_self_apply s v)
  exact ⟨(h s t).injective,(h t s).surjective⟩

/-- The compact actions are equivalent for arbitrary exponents on the two orders. -/
def RealInducedCompactPermutationStatement : Prop :=
  ∀ (N : ℕ) (B : BlockShape N) (π : Blocks ℝ B), (∀ i, (π i).IsIrreducibleAdmissible) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s t : Fin B.length → ℂ),
    ∃ T : (inducedRep π s).IntertwiningMap (inducedRep (permutedBlocks σ π) t), Function.Bijective T

theorem realInducedCompactPermutation : RealInducedCompactPermutationStatement := by
  intro N B π hπ σ s t
  obtain ⟨x,A,hA⟩ := generic_permutation hπ σ
  let E := changeExponents B π s x
  let F := changeExponents (permutedShape B σ) (permutedBlocks σ π) (permutedParameter σ x) t
  let T := F.comp (A.val.comp E)
  have hK := (HarishChandraPair.mem_coefficientIntertwiners.mp A.property).1
  refine ⟨T.intertwiningMap_of_isIntertwiningMap _ _ ?_, ?_⟩
  · intro k v
    simp only [T,E,F,LinearMap.comp_apply,changeExponents_inducedRep_apply,hK]
  · change Function.Bijective T
    exact (exponent_bijective (permutedBlocks σ π) (permutedParameter σ x) t).comp
      (hA.comp (exponent_bijective π s x))

#check RealInducedCompactPermutationStatement
end Langlands.NormalizedIntertwining.Archimedean
