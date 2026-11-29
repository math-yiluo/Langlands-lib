import Langlands.BaseChange.TwistedLeviInductionTransferProof
import Langlands.BaseChange.TwistedCharacter.TwistRegularity

/-! # Test-function evaluation preserves goodness under subtraction -/

noncomputable section

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear HarmonicAnalysis MeasureTheory

universe u v z

private theorem sum_zeroExtension {ι : Type*} [DecidableEq ι] (s t : Finset ι) (hst : s ⊆ t)
    (a b : ι → ℂ) :
    ∑ i ∈ t, (if i ∈ s then a i else 0) * b i = ∑ i ∈ s, a i * b i := by
  rw [← Finset.sum_subset hst (fun i _ hi => by simp [hi] :
    ∀ i ∈ t, i ∉ s → (if i ∈ s then a i else 0) * b i = 0)]
  exact Finset.sum_congr rfl fun i hi => by simp [hi]

set_option maxHeartbeats 800000 in
/-- On a Levi product, subtracting evaluation at a test preserves compact domination
and regularity on induced families. -/
theorem twistedLeviTraceGood : TwistedLeviTraceGoodStatement.{u,v,z} := by
  classical
  intro F _ _ _ _ _ E _ _ _ _ _ σ l n hE
  let := hE.1
  let : ∀ D : BlockShape n, MeasurableSpace (D.Levi E) := fun _ => borel _
  let : ∀ D : BlockShape n, BorelSpace (D.Levi E) := fun _ => ⟨rfl⟩
  let : ∀ D : BlockShape n, T2Space (D.Levi E) := levi_t2Space_of_finite F E
  let : ∀ D : BlockShape n, LocallyCompactSpace (D.Levi E) :=
    levi_locallyCompactSpace_of_finite F E
  let : ∀ D : BlockShape n, TotallyDisconnectedSpace (D.Levi E) :=
    levi_totallyDisconnectedSpace_of_finite F E
  intro B μ _ Φ φ hc hr
  constructor
  · obtain ⟨J, _, hVan⟩ := hc
    obtain ⟨K, hKJ, hK, hInv⟩ :=
      Hecke.TestFunction.commonCompactOpenBiInvariance (B.Levi E) {φ} J
    refine ⟨K, hK, ?_⟩
    intro X _ _ Ξ hΞ hirr hBot A
    have hBotJ : fixedVectors Ξ J.toSubgroup = ⊥ :=
      le_bot_iff.mp ((fixedVectors_antitone Ξ hKJ).trans_eq hBot)
    have hzero : Hecke.integratedAction μ Ξ hΞ.1 φ = 0 := by
      apply LinearMap.range_eq_bot.mp
      exact le_bot_iff.mp ((Hecke.integratedAction_range_le_fixedVectors μ Ξ hΞ.1
        (hInv φ (Finset.mem_singleton_self φ))).trans_eq hBot)
    have htr : twistedDistribution μ Ξ hΞ A.toLinearMap φ = 0 := by
      rw [twistedDistribution_apply, ← map_zero (FiniteRankEnd.trace (V := X))]
      congr 1
      apply Subtype.ext
      change (Hecke.integratedAction μ Ξ hΞ.1 φ).comp A.toLinearMap = 0
      rw [hzero, LinearMap.zero_comp]
    change Φ _ - twistedDistribution μ Ξ hΞ A.toLinearMap φ = 0
    rw [hVan X Ξ hΞ hirr hBotJ A, htr, sub_zero]
  · intro C hCB X _ _ Ξ hΞ hirr A
    let ν : Measure (C.Levi E) := Measure.haar
    obtain ⟨CT, hCT⟩ := twistedLeviInductionTransfer.{u,v,z} F E σ l n hE B C hCB μ ν
    obtain ⟨s, c, hReg⟩ := hr C hCB X Ξ hΞ hirr A
    obtain ⟨t, d, hTest⟩ := exists_regular_twistedDistribution_twist ν Ξ hΞ A.toLinearMap (CT φ)
    refine ⟨s ∪ t, fun m => (if m ∈ s then c m else 0) - (if m ∈ t then d m else 0), ?_⟩
    intro ψ hψ hInv hI
    let Aψ := twistTwistedIntertwiner (leviAut σ C) ψ hInv A
    have hΞψ := (isAdmissible_twist_iff ψ Ξ hψ.isOpen_ker).mpr hΞ
    have hEval := LinearMap.congr_fun (hCT X (twist ψ Ξ) hΞψ Aψ hI) φ
    change twistedDistribution ν (twist ψ Ξ) hΞψ A.toLinearMap (CT φ) =
      twistedDistribution μ _ hI (relInducedSigmaIntertwiner σ B C _ Aψ).toLinearMap φ at hEval
    change Φ _ - twistedDistribution μ _ hI
      (relInducedSigmaIntertwiner σ B C _ Aψ).toLinearMap φ = _
    rw [hReg ψ hψ hInv hI, ← hEval, hTest ψ hψ hΞψ]
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [sum_zeroExtension s (s ∪ t) Finset.subset_union_left,
      sum_zeroExtension t (s ∪ t) Finset.subset_union_right]

end Langlands.BaseChange.TwistedLeviPaleyWiener
