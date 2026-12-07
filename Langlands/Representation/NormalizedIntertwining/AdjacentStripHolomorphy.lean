import Langlands.Representation.NormalizedIntertwining.AdjacentSlicePointCancellation
import Langlands.Representation.NormalizedIntertwining.Cocycle
import Langlands.Representation.NormalizedIntertwining.IdentityPresentation
import Langlands.Representation.NormalizedIntertwining.PairFactorExistenceProof
import Langlands.Representation.NormalizedIntertwining.SquareIntegrableStrip
import Langlands.Representation.NormalizedIntertwining.TemperedHolomorphy
import Langlands.Representation.NormalizedIntertwining.UnnormalizedExistenceProof
import Langlands.Representation.Unramified.UnitaryPrincipalSeriesBlocks

/-! # Adjacent exchanges of square-integrable blocks at real differences above `-1` -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory
open scoped _root_.Polynomial

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

private theorem pairLPolynomial_ne_zero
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

private theorem abs_re_adjacentSlice_sub_lt_one {m : ℕ} (i : Fin m) (z : Unit → ℂ)
    (hz : |(z ()).re| < 1) (a b : Fin m) :
    |(adjacentSlice i z a - adjacentSlice i z b).re| < 1 := by
  simp only [adjacentSlice]
  split_ifs <;> simp [hz]

set_option maxHeartbeats 1600000 in
/-- MW §I.1 (2) extended across negative real differences above `-1` for an adjacent
exchange of square-integrable blocks. For irreducible admissible unitarizable
square-integrable blocks, adjacent indices `i`, `j = i + 1` and `-1 < Re(s_i - s_j)`,
the normalized operator `N((i j), π, ·)` is holomorphic at `s`. The proof assumes the
normalized cocycle relation and the holomorphy and nonvanishing of normalized operators
for tempered blocks on the closed positive chamber. -/
theorem adjacentSwap_normalizedHolomorphic_of_neg_one_lt
    (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} {B : BlockShape N} (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (hπ : ∀ k, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π k).representation ∧ (π k).IsAdmissible ∧
        IsUnitarizable (π k).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (π k).representation)
    {i j : Fin B.length} (hij : j.val = i.val + 1) (s : Fin B.length → ℂ)
    (hs : -1 < (s i - s j).re) :
    IsNormalizedHolomorphicAt F ψ ν (Equiv.swap i j) π s := by
  let T := F.canonicalTopologicalData
  let := T.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  have hBorel : BorelSpace F.Carrier := ⟨rfl⟩
  let σ := Equiv.swap i j
  have hne : i ≠ j := by
    intro h
    rw [h] at hij
    omega
  have hinversion : (i, j) ∈ permutationInversions B.length σ := by
    change (i, j) ∈ permutationInversions B.length (Equiv.swap i j)
    rw [permutationInversions_adjacentSwap hij.symm]
    exact Finset.mem_singleton_self _
  have htempπ (k : Fin B.length) :
      Representation.IsIrreducible (π k).representation ∧ (π k).IsAdmissible ∧
        T.IsTempered (π k).representation :=
    ⟨(hπ k).1, (hπ k).2.1, Unramified.isTempered_of_isSquareIntegrable F T (hπ k).2.2.2⟩
  by_cases hpos : 0 ≤ (s i - s j).re
  · refine (htemp p F ψ ν N B π htempπ σ s fun ij hij' => ?_).1
    change ij ∈ permutationInversions B.length (Equiv.swap i j) at hij'
    rw [permutationInversions_adjacentSwap hij.symm, Finset.mem_singleton] at hij'
    subst hij'
    exact hpos
  have hpos := not_le.mp hpos
  have hN : 0 < N := lt_of_lt_of_le (Fin.pos i) B.length_le
  have hirr (k : Fin B.length) :
      Representation.IsIrreducible (π k).representation ∧ (π k).IsAdmissible :=
    ⟨(hπ k).1, (hπ k).2.1⟩
  have hunn := unnormalizedPresentationExistence_proof.{uF, uV}
  have hpair := inversionPairFactorsExistence.{uF, uV}
  obtain ⟨P₀, hP₀⟩ := hunn p F ψ ν N B π hirr σ
  obtain ⟨LP, eP, hLeP⟩ := hpair p F ψ ν N B π hirr σ
  obtain ⟨P, hP, hregP⟩ := exists_normalizedPresentation_adjacentSwap F ψ ν hij hLeP hP₀
  obtain ⟨L, e, U, hLe, hU, hcleared⟩ := hP
  have hL : L i j ≠ 0 := pairLPolynomial_ne_zero ψ ν (hLe (i, j) hinversion).1
  let S := P.adjacentSliceRestriction hregP
  have hS : S.IsAdjacentSliceNormalization U L e := by
    intro z
    dsimp only
    rw [show S.denAt z = _ from P.adjacentSliceRestriction_denAt hregP z]
    exact hcleared (adjacentSlice i z)
  let z₀ : Unit → ℂ := adjacentDifference i j s
  have hz₀ : |(z₀ ()).re| < 1 := by
    change |(s i - s j).re| < 1
    rw [abs_lt]
    exact ⟨hs, hpos.trans one_pos⟩
  have h₀ := U.exists_isRegularAt_adjacentSlice hij hU
  -- Every normalized slice presentation has vanishing numerator where its
  -- denominator vanishes at `z₀`.
  have hvan : ∀ P' : RationalFamily π (permutedBlocks σ π) (adjacentSlice i)
      (fun z => permutedParameter σ (adjacentSlice i z)),
      P'.IsAdjacentSliceNormalization U L e → P'.denAt z₀ = 0 → ∀ f, P'.num z₀ f = 0 := by
    intro P' hP' hz f
    let R' := P'.adjacentNormalizedSlicePullback U hBorel hij hU hL hP'
    have hR' : IsNormalizedPresentation F ψ ν σ π R' :=
      ⟨L, e, U, hLe, hU, P'.adjacentNormalizedSlicePullback_cleared U hBorel hij hU hL hP'⟩
    let t := adjacentSlice i z₀
    have hdiff : adjacentDifference i j t = z₀ := adjacentDifference_slice hne z₀
    have hR'den : R'.denAt t = 0 := by
      refine (RationalFamily.adjacentNormalizedSlicePullback_denAt P' U hBorel hij hU hL hP'
        t).trans ?_
      rw [hdiff]
      exact hz
    let Bσ := permutedShape B σ
    let πσ : Blocks.{uF, max uF uV} T Bσ := permutedBlocks σ π
    let t' : Fin Bσ.length → ℂ := permutedParameter σ t
    have htempσ (k : Fin Bσ.length) :
        Representation.IsIrreducible (πσ k).representation ∧ (πσ k).IsAdmissible ∧
          T.IsTempered (πσ k).representation :=
      htempπ (σ⁻¹ k)
    have hneg : 0 ≤ (t' i - t' j).re := by
      have hti : t' i = 0 := by
        change adjacentSlice i z₀ (σ⁻¹ i) = 0
        simp [adjacentSlice, σ, Equiv.swap_apply_left, hne.symm]
      have htj : t' j = z₀ () := by
        change adjacentSlice i z₀ (σ⁻¹ j) = z₀ ()
        simp [adjacentSlice, σ, Equiv.swap_apply_right]
      rw [hti, htj, zero_sub, Complex.neg_re, neg_nonneg]
      exact hpos.le
    let iσ : Fin Bσ.length := i
    let jσ : Fin Bσ.length := j
    have hijσ : jσ.val = iσ.val + 1 := hij
    obtain ⟨⟨Q', hQ', hQ'reg⟩, hQ'ne⟩ := htemp p F ψ ν N Bσ πσ htempσ σ t' fun ij hij' => by
      have hij'' : ij ∈ permutationInversions Bσ.length (Equiv.swap iσ jσ) := hij'
      rw [permutationInversions_adjacentSwap (i := iσ) (j := jσ) hijσ.symm] at hij''
      rw [Finset.mem_singleton.mp hij'']
      exact hneg
    obtain ⟨P₃, hP₃, hP₃reg⟩ := exists_identity_presentation (ψ := ψ) (ν := ν) hunn hirr
      (σ * σ) (Equiv.swap_mul_self i j)
    have hc := hcoc p F ψ ν N B π hirr σ σ R' Q' P₃ hR' hQ' hP₃ t
    rw [hR'den, zero_mul, zero_smul] at hc
    have hcf := congrArg (fun A => A f) hc
    simp only [Representation.IntertwiningMap.smul_apply] at hcf
    have h₁ : Q'.num t' (R'.num t f) = 0 := by
      have h₂ := (smul_eq_zero.mp hcf).resolve_left (hP₃reg t).1
      exact h₂
    have hsσ : ∀ a b : Fin Bσ.length, |(t' a - t' b).re| < 1 := fun a b =>
      abs_re_adjacentSlice_sub_lt_one i z₀ hz₀ (σ⁻¹ a) (σ⁻¹ b)
    have hirrσ := squareIntegrable_induced_irreducible_of_re_sub_lt_one T hN Bσ πσ
      (fun k => ⟨(hπ (σ⁻¹ k)).1, (hπ (σ⁻¹ k)).2.2.1, (hπ (σ⁻¹ k)).2.2.2⟩) t' hsσ
    have : (induced T Bσ πσ (id t')).representation.IsIrreducible := hirrσ
    have hvalue : Q'.value t' ≠ 0 := hQ'ne _ ⟨Q', hQ', hQ'reg, rfl⟩
    have hinj : Function.Injective (Q'.value t') :=
      (Representation.IsIrreducible.injective_or_eq_zero (Q'.value t')).resolve_right hvalue
    have hR'f : R'.num t f = 0 := by
      apply hinj
      rw [map_zero]
      change ((Q'.denAt t')⁻¹ • Q'.num t') (R'.num t f) = 0
      rw [Representation.IntertwiningMap.smul_apply, h₁, smul_zero]
    apply compactRestriction_injective (permutedParameter σ t)
    rw [P'.chart, map_zero]
    have hch := R'.chart t f
    rw [hR'f, map_zero] at hch
    have hnum : R'.chartNumerator (parameterPoint T t) =
        P'.chartNumerator (parameterPoint T (adjacentDifference i j t)) := by
      exact RationalFamily.adjacentSlicePullback_chartNumerator P' _ _ t
    rw [hnum, hdiff] at hch
    exact hch.symm
  obtain ⟨Q, hQ, hQreg⟩ :=
    RationalFamily.exists_regularAdjacentSlice_of_vanishing U hij h₀ z₀ hvan S hS
  refine ⟨Q.adjacentNormalizedSlicePullback U hBorel hij hU hL hQ,
    ⟨L, e, U, hLe, hU, Q.adjacentNormalizedSlicePullback_cleared U hBorel hij hU hL hQ⟩, ?_⟩
  change (Q.adjacentNormalizedSlicePullback U hBorel hij hU hL hQ).denAt s ≠ 0
  refine (RationalFamily.adjacentNormalizedSlicePullback_denAt Q U hBorel hij hU hL hQ s).trans_ne ?_
  exact hQreg

end Langlands.NormalizedIntertwining
