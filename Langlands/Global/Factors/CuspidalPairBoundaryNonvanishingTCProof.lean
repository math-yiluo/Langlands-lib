import Langlands.Global.Factors.CuspidalPairAbsoluteConvergence
import Langlands.Global.Factors.CuspidalPairBoundaryNonvanishingTCStatement
import Langlands.Global.Factors.CuspidalPairLandauOrders
import Langlands.Global.Factors.CuspidalPairPoleTCProof
import Langlands.Global.Factors.CuspidalPartialPairOrderOneReduction

/-! # Boundary nonvanishing of partial cuspidal pair products over totally complex fields -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u uQ

open Filter Topology

namespace Langlands.Global

open NumberField Automorphic
open CuspidalPairAbsoluteConvergence (logEulerTerm)
open CuspidalPairBoundaryNonvanishing
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents pairEulerPolynomial
  residueCardinality)
open CuspidalPairLandauOrders (landauAsymptoticsReduction)
open CuspidalPairPartialContinuation
open CuspidalPartialPairOrderOne (normalizer_re_eq_zero)
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

private theorem re_horizontal (x θ : ℝ) : ((x : ℂ) + θ * Complex.I).re = x := by
  simp [Complex.mul_re]

private theorem order_eq_of_boundaryLog {L : ℂ → ℂ} {l : ℝ → ℂ} {θ : ℝ} {n : ℤ}
    (hL : MeromorphicAt L (1 + θ * Complex.I)) (hl : ContinuousOn l (Set.Ioo 1 2))
    (hexp : ∀ σ ∈ Set.Ioo (1 : ℝ) 2, Complex.exp (l σ) = L (σ + θ * Complex.I))
    (hlimit : Tendsto (fun σ : ℝ => l σ / (Real.log (1 / (σ - 1)) : ℂ))
      (𝓝[>] 1) (𝓝 (-(n : ℂ)))) :
    meromorphicOrderAt L (1 + θ * Complex.I) = n := by
  have hcontinuous : Continuous (fun σ : ℝ => (σ : ℂ) + θ * Complex.I) := by fun_prop
  have hRay : Tendsto (fun σ : ℝ => (σ : ℂ) + θ * Complex.I) (𝓝[>] 1)
      (𝓝[≠] (1 + θ * Complex.I)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (hcontinuous.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Set.Ioi 1)] with σ hσ
      refine Set.mem_compl_singleton_iff.mpr fun he => (Set.mem_Ioi.mp hσ).ne' ?_
      simpa [Complex.add_re, Complex.mul_re] using congrArg Complex.re he
  have hfinite : meromorphicOrderAt L (1 + θ * Complex.I) ≠ ⊤ := by
    intro htop
    obtain ⟨σ, hz, hσ⟩ := ((hRay.eventually (meromorphicOrderAt_eq_top_iff.mp htop)).and
      (Ioo_mem_nhdsGT (show (1 : ℝ) < 2 from one_lt_two))).exists
    exact Complex.exp_ne_zero (l σ) ((hexp σ hσ).trans hz)
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hfinite
  have hmlimit := LogarithmicAsymptotics.tendsto_div_log_of_meromorphicOrderAt
    hL hm.symm one_lt_two hl hexp
  have hmn : m = n := by
    exact_mod_cast (neg_inj.mp (tendsto_nhds_unique hmlimit hlimit))
  rw [← hm, hmn]

section NumberField

variable {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
  {r t : ℕ} {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}

/-- The continued Euler product of split-centre-trivial cusps is nonvanishing
at every point of the boundary. -/
private theorem exists_normalizedPartialPairL
    (hcont : PartialPairContinuationAt.{u, u} F)
    (hT : HasUnitaryCentralCharacter T) (hT' : HasUnitaryCentralCharacter T')
    (hTs : CuspidalPairPoles.IsTrivialOnSplitCentre T)
    (hTs' : CuspidalPairPoles.IsTrivialOnSplitCentre T')
    (P : CuspidalSpectralPresentation.{u, u} T) (P' : CuspidalSpectralPresentation.{u, u} T')
    (hPa : HasIrreducibleAdmissibleComponents P) (hPa' : HasIrreducibleAdmissibleComponents P')
    (S : Finset (FinitePlace F)) (hP : P.exceptional ⊆ S) (hP' : P'.exceptional ⊆ S) :
    ∃ L : ℂ → ℂ, IsPartialPairLFunction P P' hP hP' L ∧
      ∀ θ : ℝ, meromorphicOrderAt L (1 + θ * Complex.I) ≤ 0 := by
  have hconv := cuspidalPairAbsoluteConvergence.{u, u}
  obtain ⟨L, hExp, hL, -⟩ := hcont r t T T' hT hT' hTs hTs' P P' hPa hPa' S hP hP'
  refine ⟨L, hL, fun θ => ?_⟩
  let l (σ : ℝ) := ∑' x : {v : FinitePlace F // v ∉ S} × ℕ,
    logEulerTerm P P' hP hP' x.1 x.2 (σ + θ * Complex.I)
  have hl : ContinuousOn l (Set.Ioo 1 2) :=
    (differentiableOn_logSeries P P' hP hP' (fun σ hσ =>
      (hconv F r t T T' hT hT' P P' S hP hP' σ
        (by simpa only [Complex.ofReal_re] using hσ)).1)).continuousOn.comp
        (by fun_prop) (fun σ hσ => by
          change 1 < ((σ : ℂ) + θ * Complex.I).re
          rw [re_horizontal]
          exact hσ.1)
  have hexp (σ : ℝ) (hσ : σ ∈ Set.Ioo (1 : ℝ) 2) :
      Complex.exp (l σ) = L (σ + θ * Complex.I) :=
    (hExp _ (by simpa only [re_horizontal] using hσ.1)).symm
  have hmer := hL.1 (1 + θ * Complex.I) (Set.mem_univ _)
  have hlimits := landauAsymptoticsReduction hconv F hcont
    r t T T' hT hT' hTs hTs' P P' hPa hPa' S hP hP' θ
  by_cases hself : θ = 0 ∧ ∃ hrt : r = t,
    OperatorRealization.IsContragredientOf (n := t + 1) (hrt ▸ T.realization) T'.realization
  · rw [order_eq_of_boundaryLog (n := -1) hmer hl hexp
      (by simpa [l] using hlimits.1 hself)]
    decide
  · rw [order_eq_of_boundaryLog (n := 0) hmer hl hexp
      (by simpa [l] using hlimits.2 hself)]
    decide

private theorem twistedSpectrum (P : CuspidalSpectralPresentation.{u, uQ} T)
    (Q : CuspidalSpectralPresentation.{u, u} T) (χ : HeckeCharacter F)
    (v : FinitePlace F) (hP : v ∉ P.exceptional) (hQ : v ∉ (Q.heckeDeterminantTwist χ).exceptional) :
    (Q.heckeDeterminantTwist χ).spectralSystem.eigenvalues v hQ =
      (P.spectralSystem.eigenvalues v hP).scale (χ.finiteUniformizerValue v) := by
  classical
  have hv : v ∉ Q.exceptional := fun h =>
    hQ (by rw [Q.heckeDeterminantTwist_exceptional]; exact Finset.mem_union_left _ h)
  rw [P.spectralSystem_eigenvalues_eq Q v hP hv]
  rfl

/-- The norm twists rescale the two spectra by `qᵥ^a` and `qᵥ^b`.
These multipliers cancel the translation by `a + b` in the Euler variable. -/
private theorem partialEulerFactor_twist_shift
    (P : CuspidalSpectralPresentation.{u, uQ} T) (P' : CuspidalSpectralPresentation.{u, uQ} T')
    (Q : CuspidalSpectralPresentation.{u, u} T) (Q' : CuspidalSpectralPresentation.{u, u} T')
    (a b : ℂ) {S : Finset (FinitePlace F)} (hP : P.exceptional ⊆ S) (hP' : P'.exceptional ⊆ S)
    (hQ : (Q.heckeDeterminantTwist (HeckeCharacter.normPower F (-a))).exceptional ⊆ S)
    (hQ' : (Q'.heckeDeterminantTwist (HeckeCharacter.normPower F (-b))).exceptional ⊆ S)
    (v : {v : FinitePlace F // v ∉ S}) (s : ℂ) :
    partialEulerFactor (Q.heckeDeterminantTwist (HeckeCharacter.normPower F (-a)))
      (Q'.heckeDeterminantTwist (HeckeCharacter.normPower F (-b))) hQ hQ' v (s + (a + b)) =
      partialEulerFactor P P' hP hP' v s := by
  simp only [partialEulerFactor, twistedSpectrum P Q _ v.1 (fun h => v.2 (hP h)),
    twistedSpectrum P' Q' _ v.1 (fun h => v.2 (hP' h))]
  apply congrArg Inv.inv
  obtain ⟨x, hx⟩ := Unramified.Eigenvalues.ofTuple_surjective (r + 1)
    (P.spectralSystem.eigenvalues v.1 fun h => v.2 (hP h))
  obtain ⟨y, hy⟩ := Unramified.Eigenvalues.ofTuple_surjective (t + 1)
    (P'.spectralSystem.eigenvalues v.1 fun h => v.2 (hP' h))
  rw [← hx, ← hy]
  let α := (HeckeCharacter.normPower F (-a)).finiteUniformizerValue v.1
  let β := (HeckeCharacter.normPower F (-b)).finiteUniformizerValue v.1
  have hq : (residueCardinality v.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (by have := CuspidalPairEulerConvergence.two_le_residueCardinality v.1; omega)
  have hshift : (α : ℂ) * (β : ℂ) *
      RankinSelberg.spectralPoint (residueCardinality v.1) (s + (a + b)) =
      RankinSelberg.spectralPoint (residueCardinality v.1) s := by
    simp only [α, β, NormPowerTwist.finiteUniformizerValue_normPower, neg_neg,
      RankinSelberg.spectralPoint]
    rw [← Complex.cpow_add _ _ hq, ← Complex.cpow_add _ _ hq]
    congr 1
    ring
  change (pairEulerPolynomial ((Unramified.Eigenvalues.ofTuple x).scale α)
    ((Unramified.Eigenvalues.ofTuple y).scale β)).eval _ = _
  simp only [Unramified.Eigenvalues.scale_ofTuple,
    RankinSelbergGlobal.EqualEulerLocal.eval_pairEulerPolynomial_ofTuple, Units.val_mul]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  rw [← hshift]
  ring

private theorem exists_enlargedPartialPairL_of_continuation
    (hcont : PartialPairContinuationAt.{u, u} F)
    (hT : HasUnitaryCentralCharacter T) (hT' : HasUnitaryCentralCharacter T')
    (P : CuspidalSpectralPresentation.{u, uQ} T) (P' : CuspidalSpectralPresentation.{u, uQ} T')
    (S : Finset (FinitePlace F)) (hP : P.exceptional ⊆ S) (hP' : P'.exceptional ⊆ S) :
    ∃ (S₀ : Finset (FinitePlace F)) (hS : S ⊆ S₀) (L₀ : ℂ → ℂ),
      IsPartialPairLFunction P P' (hP.trans hS) (hP'.trans hS) L₀ ∧
        ∀ y : ℝ, meromorphicOrderAt L₀ (1 + y * Complex.I) ≤ 0 := by
  classical
  obtain ⟨a, hU, ha, _⟩ := NormPowerTwist.exists_normPower_twist T
  obtain ⟨b, hU', hb, _⟩ := NormPowerTwist.exists_normPower_twist T'
  have hare : a.re = 0 := by
    obtain ⟨_, hωu, hω⟩ := hT
    exact normalizer_re_eq_zero hω hωu ha
  have hbre : b.re = 0 := by
    obtain ⟨_, hωu, hω⟩ := hT'
    exact normalizer_re_eq_zero hω hωu hb
  have hd : (a + b).re = 0 := by simp only [Complex.add_re, hare, hbre, add_zero]
  obtain ⟨Q, hQ⟩ := cuspidalAllLocalIrreduciblePresentationExistence.{u, uQ} F r T P
  obtain ⟨Q', hQ'⟩ := cuspidalAllLocalIrreduciblePresentationExistence.{u, uQ} F t T' P'
  let χ := HeckeCharacter.normPower F (-a)
  let χ' := HeckeCharacter.normPower F (-b)
  let Q₀ := Q.heckeDeterminantTwist χ
  let Q₀' := Q'.heckeDeterminantTwist χ'
  let S₀ := (S ∪ Q₀.exceptional) ∪ Q₀'.exceptional
  have hS : S ⊆ S₀ := Finset.subset_union_left.trans Finset.subset_union_left
  have hQ₀ : Q₀.exceptional ⊆ S₀ := Finset.subset_union_right.trans Finset.subset_union_left
  have hQ₀' : Q₀'.exceptional ⊆ S₀ := Finset.subset_union_right
  obtain ⟨M, hM, horder⟩ := exists_normalizedPartialPairL hcont hU hU' ha hb Q₀ Q₀'
    (Q.heckeDeterminantTwist_hasIrreducibleAdmissibleComponents χ hQ)
    (Q'.heckeDeterminantTwist_hasIrreducibleAdmissibleComponents χ' hQ') S₀ hQ₀ hQ₀'
  refine ⟨S₀, hS, fun s => M (s + (a + b)), ⟨?_, ?_⟩, fun y => ?_⟩
  · exact meromorphicOn_univ.mpr
      (Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr (meromorphicOn_univ.mp hM.1))
  · obtain ⟨σ, hprod⟩ := hM.2
    refine ⟨σ, fun s hs => ?_⟩
    have heuler (v : {v : FinitePlace F // v ∉ S₀}) :
        partialEulerFactor Q₀ Q₀' hQ₀ hQ₀' v (s + (a + b)) =
          partialEulerFactor P P' (hP.trans hS) (hP'.trans hS) v s :=
      partialEulerFactor_twist_shift P P' Q Q' a b (hP.trans hS) (hP'.trans hS) hQ₀ hQ₀' v s
    simpa only [heuler] using hprod (s + (a + b))
      (by simpa only [Complex.add_re, hd, add_zero] using hs)
  · rw [meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt]
    have hpoint :
        1 + y * Complex.I + (a + b) = 1 + (↑(y + (a + b).im) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hd]
    rw [hpoint]
    exact horder (y + (a + b).im)

/-- At a fixed field, partial continuation for split-centre-trivial pairs gives
boundary nonvanishing for all unitary cuspidal pairs. -/
theorem cuspidalPairBoundaryNonvanishingAt_of_continuation
    (hcont : PartialPairContinuationAt.{u, u} F) :
    CuspidalPairBoundaryNonvanishingAt.{u, uQ} F := by
  intro r t T T' hT hT' P P' S hP hP'
  obtain ⟨S₀, hS, L₀, hL₀, hOrder⟩ :=
    exists_enlargedPartialPairL_of_continuation hcont hT hT' P P' S hP hP'
  exact ⟨exists_isPartialPairLFunction_of_superset hP hP' hS ⟨L₀, hL₀⟩,
    fun L hL y => meromorphicOrderAt_nonpos_of_superset hP hP' hS hL₀ hL (hOrder y)⟩

end NumberField

/-- The completed pole theorem over totally complex fields supplies the fieldwise
partial continuation for the Landau argument. -/
theorem cuspidalPairBoundaryNonvanishingTC :
    CuspidalPairBoundaryNonvanishingTCStatement.{u, uQ} := by
  intro F _ _ _ _
  exact cuspidalPairBoundaryNonvanishingAt_of_continuation
    (exists_partialPairL (cuspidalPairPoleAt_of_TC CuspidalPairPoles.cuspidalPairPoleTC F)
      cuspidalPairAbsoluteConvergence)

end Langlands.Global
