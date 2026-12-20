import Langlands.Global.GeneralLinearResidualDatumOuterShift
import Langlands.Global.GeneralLinearResidualCuspidalPairGrowth

/-! # Removing the first-to-last jump from the datum expansion -/
noncomputable section
open NumberField Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Langlands.Global.GeneralLinearResidual
open CuspidalPairPoles (IsTrivialOnSplitCentre)
variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    {a b : ℕ} {d : Fin b → ℕ} {hd : ∑ i, (d i + 1) = a + 1}
    {S : ∀ i, CuspidalOperatorRealization F (d i)}

/-- An equal-label pair involving at least one slot strictly between the endpoints. -/
def HasInteriorRepetition {α : Type*} (T : Fin b → α) : Prop :=
  ∃ j h, j < h ∧ T j = T h ∧ ¬ ((∀ i, j ≤ i) ∧ ∀ i, i ≤ h)

namespace DatumGramContour
variable {C : DatumGramContour F a d hd} {hc : C.HasCorootChart} {hb : 0 < b}
    {φ : AdelicGL F (a + 1) → ℂ} {g R : Fin C.l → (Fin b → ℂ) → ℂ}
    {f : (Fin b → ℝ) → ℂ}
local notation "Y" => (Fin b → ℝ)

/-- For arbitrary repetitions, one may omit the first-to-last pair before testing
membership of the sum in the interval span. -/
theorem pathJumpSum_mem_iff (hg : C.IsInversionNumerator hc g (sourceLabels S) R)
    {A η : ℝ} {X : ℕ → DatumCentreSpace d}
    (hX : (datumSingletonChart d hb).IsOrderedPath X A η)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    {t : ℕ} (ht : t < b)
    (J : ∀ j : Fin t, ↥((datumSingletonChart d hb).joinTargets (sourceLabels S)
      (j.castLE ht.le)) → Y → Y → ℂ)
    (hJ : ∀ j h, C.IsPathJump hc g (D := datumSingletonChart d hb) (sourceLabels S) X S f A η
      (j.castLE ht.le) h (J j h)) :
    (∑ j, ∑ h, J j h) ∈ intervalGramSpan b (HasCommonDatumClass F S) ↔
    (∑ j : Fin t, ∑ h : ↥((datumSingletonChart d hb).joinTargets (sourceLabels S) (j.castLE ht.le)),
        if (∀ i, j.castLE ht.le ≤ i) ∧ (∀ i, i ≤ h.val) then 0 else J j h) ∈
      intervalGramSpan b (HasCommonDatumClass F S) := by
  have aux (W : Submodule ℂ (Y → Y → ℂ)) (v w : Y → Y → ℂ) (h : v - w ∈ W) :
      v ∈ W ↔ w ∈ W := by
    constructor
    · intro hv
      simpa only [sub_sub_cancel] using W.sub_mem hv h
    · intro hw
      simpa only [sub_add_cancel] using W.add_mem h hw
  apply aux
  · simp only [← Finset.sum_sub_distrib]
    apply Submodule.sum_mem
    intro j _
    apply Submodule.sum_mem
    intro h _
    split
    · rename_i he
      rw [sub_zero]
      exact (hJ j h).mem_of_extremes hg.complete hX he.1 he.2 hf hs
    · rw [sub_self]
      exact Submodule.zero_mem _

/-- All possible jumps are covered by the extreme pair shift. -/
theorem HasIntervalJumps.of_noInteriorRepetition (hb : 0 < b)
    (hg : C.IsInversionNumerator hc g (sourceLabels S) R)
    (h : ¬ HasInteriorRepetition (sourceLabels S))
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    C.HasIntervalJumps hc hb g f S := by
  refine ⟨0, 1 / 2, by norm_num, le_rfl, fun X hX v hv => ?_⟩
  obtain ⟨J, hJ, rfl⟩ := hv
  refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun k _ => ?_
  obtain ⟨hlt, heq⟩ := HeightIntervalChart.mem_joinTargets.mp k.property
  have he := Classical.byContradiction fun hn => h ⟨_, _, hlt, heq, hn⟩
  exact (hJ j k).mem_of_extremes hg.complete hX he.1 he.2 hf hs

/-- An averaged pairing on a regular initial plane has an interval expansion
when only the two outer slots can repeat a class. -/
theorem expansion_of_noInteriorRepetition (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)
    (hb : 1 < b) (hS : ∀ j, IsTrivialOnSplitCentre (S j))
    (hφ : IsCuspidalDatumSection d hd S φ) (h : ¬ HasInteriorRepetition (sourceLabels S))
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    ∃ u : DatumCentreSpace d, C.Regular (C.centreEquiv.symm u) ∧ C.IntegrableInitialKernel φ f u ∧
      C.averagedPairing hc φ f u ∈ intervalGramSpan b (HasCommonDatumClass F S) := by
  have hb' : 0 < b := by omega
  obtain ⟨g, R, H⟩ := (cuspidalPairGrowth F).inversion hb' hS hφ C hc
  exact H.expansion hS hφ hb hf hs (.of_noInteriorRepetition hb' H.1 h hf hs)

end DatumGramContour
open DatumGramContour

/-- The contour condition restricted to repetitions involving an interior source slot. -/
def AllInteriorDatumJumps : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    (n b : ℕ) (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = n + 1)
    (S : ∀ i, CuspidalOperatorRealization K (d i)) (hb : 3 ≤ b),
    (∀ i, IsTrivialOnSplitCentre (S i)) → HasInteriorRepetition (sourceLabels S) →
    ∀ (φ : AdelicGL K (n + 1) → ℂ), IsCuspidalDatumSection d hd S φ →
    ∀ (C : DatumGramContour K n d hd) (hc : C.HasCorootChart) g R,
      C.IsInversionContinuation hc (Nat.lt_of_lt_of_le (by decide : 0 < 3) hb) φ (sourceLabels S) g R →
      ∀ (f : (Fin b → ℝ) → ℂ), ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
        C.HasIntervalJumps hc (Nat.lt_of_lt_of_le (by decide : 0 < 3) hb) g f S

theorem residualSpehDatum_of_interiorJumps (hj : AllInteriorDatumJumps) :
    GeneralLinearResidualSpehDatumStatement := by
  apply residualSpehDatum_of_repeatedJumps
  intro K _ _ _ n b d hd S hb hS _ φ hφ C hc g R H f hf hs
  by_cases h : HasInteriorRepetition (sourceLabels S)
  · exact hj K n b d hd S hb hS h φ hφ C hc g R H f hf hs
  · exact .of_noInteriorRepetition _ H.1 h hf hs

end Langlands.Global.GeneralLinearResidual
