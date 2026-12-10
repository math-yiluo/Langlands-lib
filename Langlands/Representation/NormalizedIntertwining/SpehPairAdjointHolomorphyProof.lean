import Langlands.Representation.NormalizedIntertwining.AdjacentAdjointHolomorphy
import Langlands.Representation.NormalizedIntertwining.SpehBlockUnitarizability
import Langlands.Representation.NormalizedIntertwining.SpehPairHolomorphyReductionProof

/-!
# Adjoint transfer of holomorphy for two Speh blocks

Proof of `SpehPairAdjointHolomorphyStatement`: for a pair `J = (J₀, J₁)` of p-adic Speh
blocks and the swapped pair `J' = (J₁, J₀)`, holomorphy of `N(σ, J', ·)` at `(-c̄', -c̄)`
implies holomorphy of `N(σ, J, ·)` at `s = (c, c')`. This is the holomorphy implication that
results from the compact Hermitian form (`adjoint`) of the duality of MW §I.1 (4), printed
p. 607. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

/-- Adjoint transfer of holomorphy for two p-adic Speh blocks: for `J = (J₀, J₁)` and the
swapped pair `J' = (J₁, J₀)`, if `N(σ, J', ·)` is holomorphic at `(-c̄', -c̄)`, then
`N(σ, J, ·)` is holomorphic at `s = (c, c')`. -/
theorem spehPairAdjointHolomorphy : SpehPairAdjointHolomorphyStatement.{uF, uV} := by
  intro p _ F ψ ν n n' hn hn' δ δ' hδ hδ' k k' J J' hJ0 hJ1 hJ'0 hJ'1 s hhol
  let T := F.canonicalTopologicalData
  let := T.topology
  -- Irreducibility of `J 1` and of the contragredient of `J 0`, read off the pair factors of
  -- a presentation of `N(σ, J', ·)`.
  have hinv : ((0 : Fin 2), (1 : Fin 2)) ∈ permutationInversions 2 (Equiv.swap 0 1) := by
    rw [permutationInversions_adjacentSwap (i := (0 : Fin 2)) (j := 1) rfl]
    exact Finset.mem_singleton_self _
  obtain ⟨_, ⟨L, e, _, hLe, _⟩, _⟩ := id hhol
  obtain ⟨hirr1, hirr0'⟩ := (hLe (0, 1) hinv).1.isIrreducible
  rw [hJ'0] at hirr1
  have hadm0 : (J 0).IsAdmissible := IsSpehBlock.isAdmissible hδ.2.2.isAdmissible hJ0
  have hadm1 : (J 1).IsAdmissible := IsSpehBlock.isAdmissible hδ'.2.2.isAdmissible hJ1
  have hirr0 : Representation.IsIrreducible (J 0).representation := by
    have h := hirr0'
    unfold contragredientBlock at h
    rw [hJ'1] at h
    let := T.generalLinearTopologicalGroup
      ((Shahidi.twoBlocks ((k + 1) * n) ((k' + 1) * n') (Nat.mul_pos k.succ_pos hn)
        (Nat.mul_pos k'.succ_pos hn')).size 0)
    exact (SmoothRep.isIrreducible_contragredient_iff (compactOpen_cofinal F T _) (J 0)
      hadm0).mp h
  have hπ : ∀ i, Representation.IsIrreducible (J i).representation ∧ (J i).IsAdmissible := by
    intro i
    fin_cases i
    · exact ⟨hirr0, hadm0⟩
    · exact ⟨hirr1, hadm1⟩
  -- Unitarizability of the two blocks.
  have hU : ∀ i, IsUnitarizable (J i).representation := by
    intro i
    fin_cases i
    · exact IsSpehBlock.isUnitarizable hδ hJ0 hirr0
    · exact IsSpehBlock.isUnitarizable hδ' hJ1 hirr1
  -- Apply the adjacent adjoint transfer; its hypothesis is the given one, transported from
  -- `J'` to the permuted blocks `σ(J, J') = (J', J)`.
  refine adjacentSwap_normalizedHolomorphicAt_of_adjoint ψ ν J hπ
    (fun i => Classical.choice (hU i)) (i := 0) (j := 1) rfl s ?_
  refine isNormalizedHolomorphicAt_of_heq (Nat.add_comm _ _)
    (twoBlocks_heq_permutedShape _ _) HEq.rfl ?_ ?_ hhol
  · apply Function.hfunext rfl
    intro i j hij
    cases hij
    fin_cases i
    · exact heq_of_eq hJ'0
    · exact heq_of_eq hJ'1
  · apply heq_of_eq
    funext i
    fin_cases i <;> rfl

end Langlands.NormalizedIntertwining
