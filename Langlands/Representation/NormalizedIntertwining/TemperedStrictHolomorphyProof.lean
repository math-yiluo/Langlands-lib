import Langlands.Representation.NormalizedIntertwining.TemperedStrictHolomorphy
import Langlands.Representation.NormalizedIntertwining.PairFactorExistenceProof
import Langlands.Representation.NormalizedIntertwining.TemperedPresentation
import Langlands.Representation.NormalizedIntertwining.TemperedNonvanishing
import Langlands.Representation.NormalizedIntertwining.TemperedNormalizingFactors
import Langlands.Representation.NormalizedIntertwining.NormalizedComposition
import Langlands.Representation.NormalizedIntertwining.TemperedValueComparison
import Langlands.Representation.NormalizedIntertwining.UnnormalizedZeroRank

/-!
# Holomorphy and nonvanishing of normalized intertwining operators in the strict tempered range

For irreducible admissible tempered blocks and `Re(s_i - s_j) > 0` on the inversions of `σ`,
an unnormalized presentation regular at `s` with value the convergent integral, scaled by the
normalizing factors, is a normalized presentation regular at `s`; every normalized value at `s`
is nonzero because the integral is nonzero there. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory Plancherel Plancherel.UnramifiedOperatorFamily
open _root_.Polynomial

universe uF uV

open TemperedStrict

/-- **Holomorphy and nonvanishing in the strict tempered range.** For irreducible admissible
tempered blocks and `Re(s_i - s_j) > 0` on `inv(σ)`, `N(σ, π, ·)` is holomorphic at `s` and its
value there is nonzero (Mœglin–Waldspurger 1989, §I.1 (2), strict case). -/
theorem temperedStrictHolomorphy : TemperedStrictHolomorphyStatement.{uF, uV} := by
  intro p _ F ψ ν N B π hπ σ s hs
  let _ : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
  let _ : MeasurableSpace F.Carrier := borel F.Carrier
  have : BorelSpace F.Carrier := ⟨rfl⟩
  have : ν.val.measure.IsAddHaarMeasure := ν.val.isAddHaar
  have hπt : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation :=
    fun i => ⟨(hπ i).1, (hπ i).2.2⟩
  -- An unnormalized presentation, regular at `s`, whose value at `s` is the integral.
  obtain ⟨P₁, hP₁, h₁s, h₁i⟩ :
      ∃ P₁ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ),
        IsUnnormalizedPresentation ν.val.measure σ π P₁ ∧ P₁.IsRegularAt s ∧
          IsIntertwiningIntegral ν.val.measure σ π s (P₁.value s) := by
    cases N with
    | zero =>
      obtain ⟨P₁, c, hc⟩ :=
        Unnormalized.exists_unnormalizedPresentation_zero F B σ π ν.val.measure
      have hl : B.length = 0 := Nat.eq_zero_of_le_zero B.length_le
      have hv : ∀ ij ∈ permutationInversions B.length σ, c < (s ij.1 - s ij.2).re :=
        fun ij _ => absurd ij.1.isLt (by omega)
      exact ⟨P₁, ⟨c, hc⟩, (hc s hv).1, (hc s hv).2⟩
    | succ m => exact exists_unnormalizedPresentation_tempered F B σ π ν.val.measure hπ s hs
  obtain ⟨L, e, hL⟩ := inversionPairFactorsExistence.{uF, uV} p F ψ ν N B π
    (fun i => ⟨(hπ i).1, (hπ i).2.1⟩) σ
  have hLs := normalizingFactors_ne_zero_of_tempered hL hπt hs
  have hden : regularEval F.canonicalTopologicalData
      (normalizingNumeratorRegular F.canonicalTopologicalData σ L) s * P₁.denAt s ≠ 0 := by
    rw [regularEval_normalizingNumeratorRegular]
    exact mul_ne_zero hLs.1 h₁s
  refine ⟨⟨normalizedScale L e P₁ ⟨s, hden⟩,
    isNormalizedPresentation_normalizedScale hL hP₁ ⟨s, hden⟩, hden⟩, ?_⟩
  rintro A ⟨P', ⟨L', e', P₀', hL', hP₀', hrel'⟩, hP's, rfl⟩
  have hb := (normalizingFactors_ne_zero_of_tempered hL' hπt hs).2
  have hne : P₁.value s ≠ 0 :=
    intertwiningIntegral_ne_zero F B σ ν.val.measure π (fun i => (hπ i).1) s h₁i
  have hnum : P'.num s ≠ 0 := by
    refine num_ne_zero_of_relation F ν.val.measure
      (normalizingNumeratorRegular F.canonicalTopologicalData σ L')
      (normalizingDenominatorRegular F.canonicalTopologicalData σ L' e') (fun t => ?_)
      hP₀' hP₁ hP's ?_ hne
    · rw [regularEval_normalizingNumeratorRegular, regularEval_normalizingDenominatorRegular]
      exact hrel' t
    · rwa [regularEval_normalizingDenominatorRegular]
  exact smul_ne_zero (inv_ne_zero hP's) hnum

end Langlands.NormalizedIntertwining
