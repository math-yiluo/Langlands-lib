import Langlands.Global.GeneralLinearResidualDatumConeJump
import Langlands.Global.GeneralLinearResidualDatumOuterExpansion

/-! # The interval expansion after direct shifts on inversion cones -/
noncomputable section
open Filter NumberField Langlands.Analysis
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Langlands.Global.GeneralLinearResidual
open CuspidalPairPoles (IsTrivialOnSplitCentre)
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)
variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    {a b : ℕ} {d : Fin b → ℕ} {hd : ∑ i, (d i + 1) = a + 1}
    {S : ∀ i, CuspidalOperatorRealization F (d i)}

/-- A rank-preserving permutation can invert a repeated pair for which the
straight shift inside the inversion cone does not apply. -/
def HasObstructedPair {α : Type*} (d : Fin b → ℕ) (L : Fin b → α) : Prop :=
  ∃ (w : Equiv.Perm (Fin b)), (∀ i, d (w i) = d i) ∧
    ∃ j h, j < h ∧ L j = L h ∧ w h < w j ∧ ¬ AllowsPairShift L w j h

namespace DatumGramContour
variable {C : DatumGramContour F a d hd} {hc : C.HasCorootChart} {hb : 0 < b}
    {φ : AdelicGL F (a + 1) → ℂ} {g R : Fin C.l → (Fin b → ℂ) → ℂ}
    {f : (Fin b → ℝ) → ℂ}
local notation "Y" => (Fin b → ℝ)

/-- The remaining terms may cancel both within a jump and across the path. -/
def HasRemainingJumps (C : DatumGramContour F a d hd) (hc : C.HasCorootChart) (hb : 0 < b)
    (g : Fin C.l → (Fin b → ℂ) → ℂ) (f : Y → ℂ)
    (S : ∀ i, CuspidalOperatorRealization F (d i)) : Prop :=
  ∃ A η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ ∀ X : ℕ → DatumCentreSpace d,
    (datumSingletonChart d hb).IsOrderedPath X A η →
    ∀ J : ∀ j : Fin (b - 1), ↥((datumSingletonChart d hb).joinTargets (sourceLabels S)
        (j.castLE (Nat.sub_le b 1))) → Y → Y → ℂ,
      (∀ j k, C.IsPathJump hc (C.remainingTerms hc (sourceLabels S) g
        (j.castLE (Nat.sub_le b 1)) k.val) (D := datumSingletonChart d hb) (sourceLabels S)
        X S f A η (j.castLE (Nat.sub_le b 1)) k (J j k)) →
      (∑ j, ∑ k, J j k) ∈ intervalGramSpan b (HasCommonDatumClass F S)

theorem HasRemainingJumps.interval (H : C.HasRemainingJumps hc hb g f S)
    (hg : C.IsInversionNumerator hc g (sourceLabels S) R) (hr : C.HasConeBounds hc R)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    C.HasIntervalJumps hc hb g f S := by
  obtain ⟨A, η, hη, hsmall, h⟩ := H
  refine ⟨A, η, hη, hsmall, fun X hX v hv => ?_⟩
  obtain ⟨J, hJ, rfl⟩ := hv
  choose K hK hsub using fun j k => (hJ j k).exists_remaining hg hr hX hf hs
  apply (Submodule.sub_mem_iff_left _ (h X hX K hK)).mp
  simp only [← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun k _ => hsub j k

theorem IsPathJump.eq_zero {A η : ℝ} {X : ℕ → DatumCentreSpace d} {j : Fin b}
    {k : ↥((datumSingletonChart d hb).joinTargets (sourceLabels S) j)} {v : Y → Y → ℂ}
    (H : C.IsPathJump hc 0 (D := datumSingletonChart d hb) (sourceLabels S) X S f A η j k v) :
    v = 0 := by
  obtain ⟨u, c, r, M, D, y, i, σ, heq, he, hD, hJ, hC, had, hsep, rfl⟩ := H
  have hzero : limUnder (𝓝[≠] (0 : ℂ)) (fun _ => (0 : ℂ)) = 0 := tendsto_const_nhds.limUnder_eq
  funext x z
  simp [joinedBlockEntry, HeightIntervalChart.groupedEntry, groupedPlanePairing, blockSum,
    HeightIntervalChart.transverseResidue, hzero]

theorem HasRemainingJumps.of_noObstruction (hc : C.HasCorootChart) (hb : 0 < b)
    (h : ¬ HasObstructedPair d (sourceLabels S)) : C.HasRemainingJumps hc hb g f S := by
  refine ⟨0, 1 / 2, by norm_num, le_rfl, fun X _ J hJ => ?_⟩
  refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun k _ => ?_
  have hz : C.remainingTerms hc (sourceLabels S) g (j.castLE (Nat.sub_le b 1)) k.val = 0 := by
    obtain ⟨hlt, heq⟩ := HeightIntervalChart.mem_joinTargets.mp k.property
    funext i
    exact ite_eq_right fun hn => h ⟨_, C.weylSlot_size hc i, _, _, hlt, heq, hn⟩
  have hj := hJ j k
  rw [hz] at hj
  rw [hj.eq_zero]
  exact Submodule.zero_mem _

/-- A sufficient finite permutation test for the averaged expansion. -/
theorem expansion_of_noObstruction (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)
    (hb : 1 < b) (hS : ∀ j, IsTrivialOnSplitCentre (S j))
    (hφ : IsCuspidalDatumSection d hd S φ) (h : ¬ HasObstructedPair d (sourceLabels S))
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    ∃ u : DatumCentreSpace d, C.Regular (C.centreEquiv.symm u) ∧ C.IntegrableInitialKernel φ f u ∧
      C.averagedPairing hc φ f u ∈ intervalGramSpan b (HasCommonDatumClass F S) := by
  have hb' : 0 < b := by omega
  obtain ⟨g, R, H, hr⟩ := (((cuspidalPairGrowth F).orderedPairs hS).initial C hb' hc hS hφ).continueOnCones
  exact H.expansion hS hφ hb hf hs ((HasRemainingJumps.of_noObstruction hc hb' h).interval H.1 hr hf hs)

end DatumGramContour
open DatumGramContour

/-- It suffices to treat the residual sum for data admitting an obstructed inversion.
The spectral presentations of the input representations are available here. -/
def AllRemainingDatumJumps : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    (n b : ℕ) (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = n + 1)
    (S : ∀ i, CuspidalOperatorRealization K (d i)) (hb : 3 ≤ b),
    (∀ i, IsTrivialOnSplitCentre (S i)) → HasObstructedPair d (sourceLabels S) →
    ∀ (Q : ∀ i, CuspidalSpectralPresentation.{0,0} (S i)),
    (∀ i, HasIrreducibleAdmissibleComponents (Q i)) →
    ∀ (φ : AdelicGL K (n + 1) → ℂ), IsCuspidalDatumSection d hd S φ →
    ∀ (C : DatumGramContour K n d hd) (hc : C.HasCorootChart) g R,
      C.IsInversionContinuation hc (Nat.lt_of_lt_of_le (by decide : 0 < 3) hb) φ (sourceLabels S) g R →
      C.HasConeBounds hc R →
      ∀ (f : (Fin b → ℝ) → ℂ), ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
        C.HasRemainingJumps hc (Nat.lt_of_lt_of_le (by decide : 0 < 3) hb) g f S

theorem residualSpehDatum_of_remainingJumps (hj : AllRemainingDatumJumps) :
    GeneralLinearResidualSpehDatumStatement := by
  apply residualSpehDatum_of_averagedPairings (fun K _ _ _ => (cuspidalPairGrowth K).equalPairs)
  intro K _ _ _ n b d hd S hb hS Q hQ φ hφ f hf hs C hc
  by_cases h : HasObstructedPair d (sourceLabels S)
  · have hb' : 0 < b := by omega
    obtain ⟨g, R, H, hr⟩ := (((cuspidalPairGrowth K).orderedPairs hS).initial C hb' hc hS hφ).continueOnCones
    exact H.expansion hS hφ (by omega) hf hs
      ((hj K n b d hd S hb hS h Q hQ φ hφ C hc g R H hr f hf hs).interval H.1 hr hf hs)
  · exact C.expansion_of_noObstruction hc (by omega) hS hφ h hf hs

end Langlands.Global.GeneralLinearResidual
