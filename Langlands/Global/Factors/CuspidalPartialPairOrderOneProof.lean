import Langlands.Global.Factors.CuspidalPairAbsoluteConvergence
import Langlands.Global.Factors.CuspidalPairLandauOrders
import Langlands.Global.Factors.CuspidalPairPoleFiniteEuler
import Langlands.Global.Factors.CuspidalPairPoleProof
import Langlands.Global.Factors.CuspidalPartialPairOrderOneReduction

/-! # Exact order at one of the partial cuspidal pair L-function -/

noncomputable section

set_option autoImplicit false

universe u uQ

open Filter Topology

namespace Langlands.Global

open NumberField
open Automorphic (CuspidalOperatorRealization CuspidalSpectralPresentation OperatorRealization)
open CuspidalPairAbsoluteConvergence (logEulerTerm)
open CuspidalPairBoundaryNonvanishing
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)
open CuspidalPairLandauOrders (landauAsymptoticsReduction)
open CuspidalPairPartialContinuation (differentiableOn_logSeries partialPairContinuationReduction)
open CuspidalPairPoles
open CuspidalPartialPairOrderOne (finiteL_shift_eq_partialEulerFactor normalizer_re_eq_zero)

/-- The normalized limit of a continuous logarithm determines the finite meromorphic
order on the boundary line. -/
private theorem order_eq_of_log_limit {L : ℂ → ℂ} {l : ℝ → ℂ} {θ : ℝ} {n : ℤ}
    (hL : MeromorphicAt L (1 + θ * Complex.I)) (hl : ContinuousOn l (Set.Ioo 1 2))
    (hexp : ∀ σ ∈ Set.Ioo (1 : ℝ) 2, Complex.exp (l σ) = L (σ + θ * Complex.I))
    (hlimit : Tendsto (fun σ : ℝ => l σ / (Real.log (1 / (σ - 1)) : ℂ))
      (𝓝[>] 1) (𝓝 (-(n : ℂ)))) : meromorphicOrderAt L (1 + θ * Complex.I) = n := by
  have hRay : Tendsto (fun σ : ℝ => (σ : ℂ) + θ * Complex.I)
      (𝓝[>] 1) (𝓝[≠] (1 + θ * Complex.I)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hγ : Continuous (fun σ : ℝ => (σ : ℂ) + θ * Complex.I) := by fun_prop
      simpa only [Complex.ofReal_one] using
        (hγ.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Set.Ioi 1)] with σ hσ
      apply Set.mem_compl_singleton_iff.mpr
      intro he
      have hre : (σ : ℂ) = 1 := add_right_cancel he
      exact (Set.mem_Ioi.mp hσ).ne' (by exact_mod_cast hre)
  have hfinite : meromorphicOrderAt L (1 + θ * Complex.I) ≠ ⊤ := by
    intro htop
    obtain ⟨σ, hz, hσ⟩ := ((hRay.eventually (meromorphicOrderAt_eq_top_iff.mp htop)).and
      (Ioo_mem_nhdsGT (show (1 : ℝ) < 2 from one_lt_two))).exists
    exact Complex.exp_ne_zero (l σ) ((hexp σ hσ).trans hz)
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hfinite
  have hmLimit := LogarithmicAsymptotics.tendsto_div_log_of_meromorphicOrderAt
    hL hm.symm one_lt_two hl hexp
  have hmn : m = n := by
    exact_mod_cast (neg_inj.mp (tendsto_nhds_unique hmLimit hlimit))
  simpa [hmn] using hm.symm

/-- Completed pair continuation and squared-trace positivity supply the partial
boundary nonvanishing premise. -/
private theorem boundaryNonvanishing_of_completedPoles :
    CuspidalPairBoundaryNonvanishingStatement.{u, uQ} := by
  classical
  intro F _ _ _ r t T T' hT hT' P P' S hP hP'
  obtain ⟨a, hU, ha, _⟩ := NormPowerTwist.exists_normPower_twist T
  obtain ⟨b, hU', hb, _⟩ := NormPowerTwist.exists_normPower_twist T'
  have hare : a.re = 0 := by
    obtain ⟨_, hωu, hω⟩ := hT
    exact normalizer_re_eq_zero hω hωu ha
  have hbre : b.re = 0 := by
    obtain ⟨_, hωu, hω⟩ := hT'
    exact normalizer_re_eq_zero hω hωu hb
  let d := a + b
  have hd : d.re = 0 := by simp [d, Complex.add_re, hare, hbre]
  have hre (s : ℂ) : (s + d).re = s.re := by simp [Complex.add_re, hd]
  obtain ⟨Q, hQ⟩ := Automorphic.cuspidalAllLocalIrreduciblePresentationExistence.{u, uQ} F r T P
  obtain ⟨Q', hQ'⟩ := Automorphic.cuspidalAllLocalIrreduciblePresentationExistence.{u, uQ} F t T' P'
  let χ := HeckeCharacter.normPower F (-a)
  let χ' := HeckeCharacter.normPower F (-b)
  let U := T.heckeDeterminantTwist χ
  let U' := T'.heckeDeterminantTwist χ'
  let Q₀ := Q.heckeDeterminantTwist χ
  let Q₀' := Q'.heckeDeterminantTwist χ'
  have hQ₀ := Q.heckeDeterminantTwist_hasIrreducibleAdmissibleComponents χ hQ
  have hQ₀' := Q'.heckeDeterminantTwist_hasIrreducibleAdmissibleComponents χ' hQ'
  let S₀ := S ∪ Q₀.exceptional ∪ Q₀'.exceptional
  have hSS₀ : S ⊆ S₀ := Finset.subset_union_left.trans Finset.subset_union_left
  have hQ₀S : Q₀.exceptional ⊆ S₀ := Finset.subset_union_right.trans Finset.subset_union_left
  have hQ₀'S : Q₀'.exceptional ⊆ S₀ := Finset.subset_union_right
  have hconv := cuspidalPairAbsoluteConvergence.{u, u}
  have hcont := (partialPairContinuationReduction hconv).1 cuspidalPairPole.{u, u} F
  obtain ⟨M, hMexp, hM, _⟩ := hcont r t U U' hU hU' ha hb Q₀ Q₀' hQ₀ hQ₀' S₀ hQ₀S hQ₀'S
  have hMorder (θ : ℝ) : meromorphicOrderAt M (1 + θ * Complex.I) ≤ 0 := by
    let l (σ : ℝ) := ∑' x : {v : FinitePlace F // v ∉ S₀} × ℕ,
      logEulerTerm Q₀ Q₀' hQ₀S hQ₀'S x.1 x.2 ((σ : ℂ) + θ * Complex.I)
    have hseries := differentiableOn_logSeries Q₀ Q₀' hQ₀S hQ₀'S
      (fun σ hσ => (hconv F r t U U' hU hU' Q₀ Q₀' S₀ hQ₀S hQ₀'S (σ : ℂ)
        (by simpa using hσ)).1)
    have hl : ContinuousOn l (Set.Ioo 1 2) :=
      hseries.continuousOn.comp (by fun_prop) (fun σ hσ => by
        change 1 < ((σ : ℂ) + θ * Complex.I).re
        simpa [Complex.add_re, Complex.mul_I_re] using hσ.1)
    have hexp (σ : ℝ) (hσ : σ ∈ Set.Ioo (1 : ℝ) 2) :
        Complex.exp (l σ) = M (σ + θ * Complex.I) :=
      (hMexp _ (by simpa [Complex.add_re, Complex.mul_I_re] using hσ.1)).symm
    have hlimits := landauAsymptoticsReduction hconv F hcont
      r t U U' hU hU' ha hb Q₀ Q₀' hQ₀ hQ₀' S₀ hQ₀S hQ₀'S θ
    by_cases hself : θ = 0 ∧ ∃ hrt : r = t,
      OperatorRealization.IsContragredientOf (n := t + 1) (hrt ▸ U.realization) U'.realization
    · have horder := order_eq_of_log_limit (n := -1) (hM.meromorphic _) hl hexp
        (by simpa [l] using hlimits.1 hself)
      rw [horder]
      decide
    · have horder := order_eq_of_log_limit (n := 0) (hM.meromorphic _) hl hexp
        (by simpa [l] using hlimits.2 hself)
      rw [horder]
      rfl
  let c : FinitePairLChoice Q₀ Q₀' hQ₀ hQ₀' := standardFinitePairLChoice
  have hmatch (v : {v : FinitePlace F // v ∉ S₀}) (s : ℂ) :
      partialEulerFactor Q₀ Q₀' hQ₀S hQ₀'S v (s + d) =
        partialEulerFactor P P' (hP.trans hSS₀) (hP'.trans hSS₀) v s := by
    rw [← c.finiteL_eq_partialEulerFactor hQ₀S hQ₀'S v]
    exact finiteL_shift_eq_partialEulerFactor P P' Q Q' hQ hQ'
      (hP.trans hSS₀) (hP'.trans hSS₀) a b c v s
  have hshifted : IsPartialPairLFunction P P' (hP.trans hSS₀) (hP'.trans hSS₀)
      (fun s => M (s + d)) := by
    refine ⟨meromorphicOn_univ.mpr
      (Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hM.meromorphic), ?_⟩
    obtain ⟨σ, hσ⟩ := hM.2
    refine ⟨σ, fun s hs => ?_⟩
    obtain ⟨hsum, hprod⟩ := hσ (s + d) (by rwa [hre])
    exact ⟨hsum.congr (fun v => congrArg (fun z : ℂ => ‖z - 1‖) (hmatch v s)),
      hprod.congr_fun (fun v => (hmatch v s).symm)⟩
  refine ⟨exists_isPartialPairLFunction_of_superset hP hP' hSS₀ ⟨_, hshifted⟩, ?_⟩
  intro L hL y
  apply meromorphicOrderAt_nonpos_of_superset hP hP' hSS₀ hshifted hL
  have hpoint : (1 : ℂ) + y * Complex.I + d = 1 + ((y + d.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, hd]
  rw [meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt, hpoint]
  exact hMorder (y + d.im)

/-- At one, the supplied partial pair L-function has order `-1` for an actual
equal-rank contragredient pair and order `0` otherwise. -/
theorem cuspidalPartialPairOrderOne : CuspidalPartialPairOrderOneStatement.{u, uQ} :=
  cuspidalPartialPairOrderOne_of_pairPole cuspidalPairPole.{u, u}
    boundaryNonvanishing_of_completedPoles.{u, uQ}

end Langlands.Global
