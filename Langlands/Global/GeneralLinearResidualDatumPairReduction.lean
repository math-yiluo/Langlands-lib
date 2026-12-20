import Langlands.Global.GeneralLinearResidualPairEstimates
import Langlands.Global.GeneralLinearResidualDatumOrderedPairs
import Langlands.Global.GeneralLinearResidualDatumInversionExpansion

/-! # Residual cuspidal data from growth at infinity and jumps for repeated labels -/
noncomputable section
open NumberField
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
namespace Langlands.Global.GeneralLinearResidual
open CuspidalPairPoles (IsTrivialOnSplitCentre)
open CuspidalPairEisenstein (dualRealization)
open DatumGramContour
variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
  {a b : ℕ} {d : Fin b → ℕ} {hd : ∑ i, (d i + 1) = a + 1}
  {S : ∀ i, CuspidalOperatorRealization F (d i)}

/-- Right quotient estimates at infinity for the split-trivial pairs over `F`.
The units may be chosen separately for each pair. -/
def HasCuspidalPairGrowth (F : Type) [Field F] [NumberField F]
    [CompactSpace (AdeleQuotient F)] : Prop :=
  ∀ (r t : ℕ) (T : CuspidalOperatorRealization F r) (T' : CuspidalOperatorRealization F t),
    IsTrivialOnSplitCentre T → IsTrivialOnSplitCentre T' → HasPairArchimedeanGrowth T T'

theorem HasCuspidalPairGrowth.equalPairs (H : HasCuspidalPairGrowth F) :
    HasEqualPairContinuation F :=
  fun r T T' hs hs' => (H r r T T' hs hs').continuation hs hs'

theorem HasCuspidalPairGrowth.orderedPairs (H : HasCuspidalPairGrowth F)
    (hS : ∀ i, IsTrivialOnSplitCentre (S i)) : HasOrderedPairClearing S := by
  intro i j _ ψ hψ
  have hj := isTrivialOnSplitCentre_dualRealization F (d j) (hS j)
  exact (H (d i) (d j) (S i) (dualRealization (S j)) (hS i) hj).clearing (hS i) hj hψ

/-- A common continuation for the entire Weyl sum on a higher datum. -/
theorem HasCuspidalPairGrowth.inversion (H : HasCuspidalPairGrowth F) (hb : 0 < b)
    (hS : ∀ i, IsTrivialOnSplitCentre (S i)) {φ : AdelicGL F (a + 1) → ℂ}
    (hφ : IsCuspidalDatumSection d hd S φ) (C : DatumGramContour F a d hd)
    (hc : C.HasCorootChart) :
    ∃ g R, C.IsInversionContinuation hc hb φ (sourceLabels S) g R :=
  ((H.orderedPairs hS).initial C hb hc hS hφ).continue

/-- Only the sum of jumps for repeated labels is required. The hypothesis
retains the initial agreement and the separate inversion numerators. -/
def HasRepeatedDatumJumps (F : Type) [Field F] [NumberField F]
    [CompactSpace (AdeleQuotient F)] (a : ℕ) : Prop :=
  ∀ (b : ℕ) (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)
    (S : ∀ i, CuspidalOperatorRealization F (d i)) (hb : 3 ≤ b),
    (∀ i, IsTrivialOnSplitCentre (S i)) → ¬ Function.Injective (sourceLabels S) →
    ∀ (φ : AdelicGL F (a + 1) → ℂ), IsCuspidalDatumSection d hd S φ →
    ∀ (C : DatumGramContour F a d hd) (hc : C.HasCorootChart) g R,
      C.IsInversionContinuation hc (Nat.lt_of_lt_of_le (by decide : 0 < 3) hb) φ (sourceLabels S) g R →
      ∀ (f : (Fin b → ℝ) → ℂ), ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
        C.HasIntervalJumps hc (Nat.lt_of_lt_of_le (by decide : 0 < 3) hb) g f S

theorem HasCuspidalPairGrowth.expansion (H : HasCuspidalPairGrowth F)
    (hJ : HasRepeatedDatumJumps F a) : HasHigherDatumContourExpansion F a := by
  intro b d hd S hb hS _ _ φ hφ f hf hs C hc
  have hb' : 0 < b := by omega
  obtain ⟨g, R, h⟩ := H.inversion hb' hS hφ C hc
  apply h.expansion hS hφ (by omega) hf hs
  by_cases hinj : Function.Injective (sourceLabels S)
  · exact HasIntervalJumps.of_injective hc hb' hinj
  exact hJ b d hd S hb hS hinj φ hφ C hc g R h f hf hs

/-- The two-block estimates also supply the initial ordered products for
all higher data. The remaining jump calculation concerns repeated labels. -/
theorem residualSpehDatum_of_growth_and_repeatedJumps
    (hg : ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)],
      HasCuspidalPairGrowth K)
    (hj : ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ),
      HasRepeatedDatumJumps K n) : GeneralLinearResidualSpehDatumStatement :=
  residualSpehDatum_of_averagedPairings (fun K _ _ _ => (hg K).equalPairs)
    fun K _ _ _ n => (hg K).expansion (hj K n)

end Langlands.Global.GeneralLinearResidual
