import Langlands.Representation.NormalizedIntertwining.AdjacentUnitaryHolomorphy
import Langlands.Representation.NormalizedIntertwining.AdjacentUnitarySliceBounds
import Langlands.Representation.NormalizedIntertwining.UnnormalizedExistenceProof
import Langlands.Representation.NormalizedIntertwining.PairFactorExistenceProof

/-! # Reduction of adjacent unitary holomorphy to adjoint and inverse identities -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory
open scoped _root_.Polynomial

universe uF uV

/-- The normalized adjoint and adjacent inverse identities imply adjacent holomorphy
where the two exchanged block parameters have equal real parts. -/
def AdjacentUnitaryHolomorphyReductionStatement : Prop :=
  AdjointStatement.{uF, uV} →
    NormalizedAdjacentInverseStatement.{uF, uV} →
    AdjacentUnitaryHolomorphyStatement.{uF, uV}

private theorem pairLPolynomial_ne_zero {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n m : ℕ}
    {ρ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {ρ' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m F.Carrier)}
    {L : ℂ[X]} (hL : IsBlockPairLPolynomial F ψ ν ρ ρ' L) : L ≠ 0 := by
  cases n <;> cases m
  · exact False.elim hL
  · exact False.elim hL
  · exact False.elim hL
  · exact RankinSelberg.IsLanglandsPairLPolynomial.ne_zero hL

set_option maxHeartbeats 800000 in
/-- Dense unit-circle bounds yield a regular normalized presentation by slice cancellation. -/
theorem adjacentUnitaryHolomorphy_of_adjoint_inverse :
    AdjacentUnitaryHolomorphyReductionStatement.{uF, uV} := by
  intro hadj hinv p hp F ψ ν N B π hπ i j hij s hs
  let T := F.canonicalTopologicalData
  let := T.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  have hBorel : BorelSpace F.Carrier := ⟨rfl⟩
  let σ := Equiv.swap i j
  let Bσ := permutedShape B σ
  let πσ : Blocks.{uF, max uF uV} T Bσ := permutedBlocks σ π
  have hπ' : ∀ k : Fin B.length,
      Representation.IsIrreducible (π k).representation ∧ (π k).IsAdmissible :=
    fun k => ⟨(hπ k).1, (hπ k).2.1⟩
  have hπσ : ∀ k : Fin Bσ.length,
      Representation.IsIrreducible (πσ k).representation ∧ (πσ k).IsAdmissible :=
    fun k => hπ' (σ⁻¹ k)
  let hform (k : Fin B.length) : InvariantPositiveForm (π k).representation :=
    Classical.choice (hπ k).2.2
  have hunn := unnormalizedPresentationExistence_proof.{uF, uV}
  have hpair := inversionPairFactorsExistence.{uF, uV}
  obtain ⟨P₀, hP₀⟩ := hunn p F ψ ν N B π hπ' σ
  obtain ⟨LP, eP, hLeP⟩ := hpair p F ψ ν N B π hπ' σ
  obtain ⟨P, hP, hregP⟩ := exists_normalizedPresentation_adjacentSwap F ψ ν hij hLeP hP₀
  let iσ : Fin Bσ.length := i
  let jσ : Fin Bσ.length := j
  let σ' := Equiv.swap iσ jσ
  have hijσ : jσ.val = iσ.val + 1 := hij
  obtain ⟨Q₀, hQ₀⟩ := hunn p F ψ ν N Bσ πσ hπσ σ'
  obtain ⟨LQ, eQ, hLeQ⟩ := hpair p F ψ ν N Bσ πσ hπσ σ'
  have hinversion : (i, j) ∈ permutationInversions B.length σ := by
    change (i, j) ∈ permutationInversions B.length (Equiv.swap i j)
    rw [permutationInversions_adjacentSwap hij.symm]
    exact Finset.mem_singleton_self _
  have hLQ : LQ iσ jσ ≠ 0 := pairLPolynomial_ne_zero F ψ ν (hLeQ (iσ, jσ) hinversion).1
  let Q := Q₀.adjacentNormalization hijσ hQ₀ hLQ eQ
  have hQ : IsNormalizedPresentation.{uF, uV} F ψ ν (B := Bσ) σ' πσ Q := by
    refine ⟨LQ, eQ, Q₀, hLeQ, hQ₀, fun t => ?_⟩
    rw [show Q.denAt t = _ from Q₀.adjacentNormalization_denAt hijσ hQ₀ hLQ eQ t]
    change _ • (normalizingDenominator T σ' LQ eQ t • Q₀.num t) = _
    rw [smul_smul]
  have hregQ : ∃ z, Q.IsRegularAt (adjacentSlice jσ z) :=
    Q₀.exists_isRegularAt_adjacentNormalization_secondSlice hijσ hQ₀ hLQ eQ
  have hbound := adjacentSliceRestriction_hasBoundedSliceTestsOn
    hadj hinv hunn hπ' hform hij hP hQ hregP
  have hdense := P.dense_commonAdjacentSliceRegularLocus Q hregP hregQ
  obtain ⟨L, e, U, hLe, hU, hcleared⟩ := hP
  have hL : L i j ≠ 0 := pairLPolynomial_ne_zero F ψ ν (hLe (i, j) hinversion).1
  let S := P.adjacentSliceRestriction hregP
  have hS : S.IsAdjacentSliceNormalization U L e := by
    intro z
    dsimp only
    rw [show S.denAt z = _ from P.adjacentSliceRestriction_denAt hregP z]
    exact hcleared (adjacentSlice i z)
  obtain ⟨R, hR, hregR⟩ := S.exists_adjacentRegularPresentation_of_sliceBounds
    hBorel U hij hU hL hS (P.commonAdjacentSliceRegularLocus Q) hdense hbound
  rw [Complex.sub_re] at hs
  exact ⟨R, ⟨L, e, U, hLe, hU, hR⟩, hregR s (sub_eq_zero.mp hs)⟩

end Langlands.NormalizedIntertwining
