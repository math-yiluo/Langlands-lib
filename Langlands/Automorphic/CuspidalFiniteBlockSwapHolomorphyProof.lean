import Langlands.Automorphic.CuspidalFiniteBlockSwapHolomorphyStatement
import Langlands.Automorphic.CuspidalUnitaryLocalGenericity
import Langlands.Automorphic.CuspidalUnitaryLocalUnitarityProof
import Langlands.Representation.Classification.UnitaryGenericExhaustionProof
import Langlands.Representation.NormalizedIntertwining.CocycleLeviContinuation
import Langlands.Representation.NormalizedIntertwining.RefinedIntertwiningAtPointProof
import Langlands.Representation.NormalizedIntertwining.SquareIntegrableRefinement

/-! # Proof of holomorphy of normalized cuspidal block swaps at finite places -/

noncomputable section

universe uF uP uQ

namespace Langlands.Automorphic

open _root_.CategoryTheory Geometric NormalizedIntertwining

set_option maxHeartbeats 1000000 in
/-- The strict unitary generic exponent bounds give one positive margin for the
holomorphy and nonvanishing of the normalized swap of two cuspidal components. -/
theorem cuspidalFiniteBlockSwapHolomorphy :
    CuspidalFiniteBlockSwapHolomorphyStatement.{uF, uP, uQ} := by
  classical
  intro hcoc htemp F _ _ _ r t T T' hT hT' P P' v hI hA hI' hA' K ψ ν ρ ρ' B π τ
  let D := K.canonicalTopologicalData
  let : TopologicalSpace K.Carrier := D.topology
  obtain ⟨S₀, δ₀, s₀, hdata₀, hiso₀⟩ :=
    Classification.unitaryGenericExhaustion.{uF, uF} K D r ψ ρ
      (cuspidalUnitaryLocalGenericity F r T hT P v hI hA ψ)
      (cuspidalUnitaryLocalUnitarity F r T hT P v hI hA)
  obtain ⟨S₁, δ₁, s₁, hdata₁, hiso₁⟩ :=
    Classification.unitaryGenericExhaustion.{uF, uF} K D t ψ ρ'
      (cuspidalUnitaryLocalGenericity F t T' hT' P' v hI' hA' ψ)
      (cuspidalUnitaryLocalUnitarity F t T' hT' P' v hI' hA')
  let S : BlockRefinement B := Fin.cases S₀ (Fin.cases S₁ finZeroElim)
  let δ : ∀ i, Blocks.{uF, uF} D (S i) := Fin.cases δ₀ (Fin.cases δ₁ finZeroElim)
  let shifts : ∀ i, Fin (S i).length → ℝ := Fin.cases s₀ (Fin.cases s₁ finZeroElim)
  have hπ (i : Fin B.length) :
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible := by
    fin_cases i
    · exact ((P.localComponent v).padicObject hI hA).property
    · exact ((P'.localComponent v).padicObject hI' hA').property
  have hδ (i : Fin B.length) (j : Fin (S i).length) :
      Representation.IsIrreducible (δ i j).representation ∧
        IsUnitarizable (δ i j).representation ∧ D.IsSquareIntegrable (δ i j).representation := by
    fin_cases i
    · exact hdata₀.1 j
    · exact hdata₁.1 j
  have hiso (i : Fin B.length) : Nonempty (π i ≅ D.twistedProductInduced (S i) (δ i) (shifts i)) := by
    fin_cases i
    · exact hiso₀
    · exact hiso₁
  have hstrict (i : Fin B.length) (j : Fin (S i).length) : |shifts i j| < 1 / 2 := by
    fin_cases i
    · exact abs_lt.mpr (hdata₀.2.1 j)
    · exact abs_lt.mpr (hdata₁.2.1 j)
  let gap (a : Σ i : Fin B.length, Fin (S i).length) : ℝ := 1 - 2 * |shifts a.1 a.2|
  let gaps := insert 1 (Finset.univ.image gap)
  have hgaps : gaps.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let ε := gaps.inf' hgaps id
  have hε : 0 < ε := by
    apply (Finset.lt_inf'_iff hgaps).mpr
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact zero_lt_one
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      have ha := hstrict a.1 a.2
      change 0 < 1 - 2 * |shifts a.1 a.2|
      linarith
  have hshifts (i : Fin B.length) (j : Fin (S i).length) :
      |shifts i j| < 1 / 2 ∧ ε ≤ 1 - 2 * |shifts i j| :=
    ⟨hstrict i j, Finset.inf'_le id
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem gap (Finset.mem_univ ⟨i, j⟩)))⟩
  refine ⟨ε, hε, fun z hz => ?_⟩
  have hcoarse (i j : Fin B.length) (hij : i < j) :
      -ε < (balancedTwoBlockParameter z i - balancedTwoBlockParameter z j).re := by
    fin_cases i <;> fin_cases j <;> try (simp at hij; done)
    change -ε < (balancedTwoBlockParameter z 0 - balancedTwoBlockParameter z 1).re
    rwa [balancedTwoBlockParameter_sub]
  exact squareIntegrableRefinement_holomorphic_ne_zero refinedIntertwiningAtPoint hcoc htemp
    ψ ν π hπ S δ shifts hδ hiso τ (balancedTwoBlockParameter z)
    (refinedParameter_neg_one_lt S shifts ε hshifts (balancedTwoBlockParameter z) hcoarse)

end Langlands.Automorphic
