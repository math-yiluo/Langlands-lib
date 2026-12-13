import Langlands.Covering.KazhdanPatterson.KPRankTwoPolynomialTrace
import Langlands.Covering.KazhdanPatterson.KPCoverInducedCharacterFormulaProof

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Unramified
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection inl)
open Langlands.HarmonicAnalysis MeasureTheory.Measure Langlands.HarmonicAnalysis.Distribution
open scoped ContDiff

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open GeneralLinear.Iwasawa (diagonalUnits)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
/-- The covered induced character formula supplies the lift for paired principal series. -/
theorem KPOutsidePrincipalPair.globalLift {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    {n : ℕ} [NeZero n] (hζ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K))
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection 2 (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup 2 (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection 2 (placeCompletion K v)).ker →* rootsOfUnity n K)
    {J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin 3) (placeCompletion K v))}
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    [∀ w, TopologicalSpace
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).localCocycle
        w).Extension]
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (e : ∀ w : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    {σ : RationalGL K 2 →*
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).cocycle.Extension}
    (ν : Measure (KPAutomorphicQuotient
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs) σ))
    (hν : IsKPQuotientRightInvariant _ _ ν) (S : CuspidalOperatorRealization K 1)
    (Y : Submodule ℂ (Lp ℂ 2 ν))
    (hp : KPOutsidePrincipalPair hζ v hc ρ hJ s hs ε hε e ν hν S Y) :
    IsKPFinitePlaceGlobalLift hζ v 0 hc ρ hJ s hs ε hε e ν hν S Y := by
  obtain ⟨D, hG, P, hD, hi, hτ, hY, hS⟩ := hp
  let := D.topology
  let H := WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
  let A := WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 hc ρ
  have hA : ∀ t u, A (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u := by
    intro t u
    exact (kpFinitePlaceTwistedCocycle_apply hζ v 0 hc ρ _ _).symm.trans (hG t u)
  refine ⟨_, _, _, _, _, _, _, _, hY, hS, D, hD, ?_⟩
  exact P.isKPCharacterLift_rankTwoTransfer (kpFinitePlace_natCast_ne_zero v)
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v) A H (.inr rfl) hA hG
    (kpFinitePlace_rootsOfUnity_pow v) kpCoverInducedCharacterFormula hi hτ

/-- Use polynomial tests for powers of peaks at the distinguished parameters.
The continuous discrepancy disappears for each fixed polynomial tuple. -/
theorem KPRankTwoPolynomialTrace.toExpansion {K : Type} [Field K] [NumberField K]
    [CompactSpace (AdeleQuotient K)] {C : PositiveRankCuspidalClass K}
    {V : Finset (Global.FinitePlace K)} {I F G : Type}
    {pair lift : I → Global.FinitePlace K → Prop} {P : F → G → Prop} {p : I → G → ℂ} {q : F → ℂ}
    (hr : KPRankTwoPolynomialTrace C V pair P p q)
    (hl : ∀ i v, pair i v → lift i v) : KPRankTwoTraceExpansion C V lift P p q := by
  obtain ⟨J, w₀, x, t, ht, hx, hp, hj, b, a, hb, H⟩ := hr
  let h := fun i w => (kpSphericalPeak (t w)).eval (x i w)
  refine ⟨J, w₀, h, fun _ => b, fun i w => kpSphericalPeak_mem (hx i w) (ht w),
    fun i w he => hl i _ (hp i w (kpSphericalPeak_eq_one.mp he)), ?_, continuous_const, hb, ?_⟩
  · intro j
    obtain ⟨D, s, u, hd, hs, hu, he⟩ := hj j
    refine ⟨D, s, u, hd, hs, hu, he.mono ?_⟩
    exact fun v hv hV h₁ h₂ e => hv hV h₁ h₂ (kpSphericalPeak_eq_one.mp e)
  intro g _ _ _
  let r : ℂ := ∫ y, g y • (1 : ℂ)
  refine ⟨fun i => r * a i, ?_⟩
  intro f ft hP
  obtain ⟨z, hz⟩ := H f ft hP
  refine ⟨fun j => r * z j, ?_⟩
  intro T _
  refine ⟨0, fun _ => 0, fun _ => 0, aestronglyMeasurable_const,
    Eventually.of_forall (fun _ => ⟨le_rfl, zero_lt_one⟩), integrable_zero _ _ _, ?_⟩
  intro k
  have hk := (hz T (fun w => kpSphericalPeak (t w) ^ k)).hasSum
    (fun i => hx i w₀) (ht w₀)
  have he (w) : (kpSphericalPeak (t w)).eval (t w) = 1 := kpSphericalPeak_eq_one.mpr rfl
  simp only [Polynomial.eval_pow, he, one_pow, Finset.prod_const_one, one_smul,
    Finset.prod_pow] at hk
  have hi : (∫ y, g y • b) = r * b := by
    unfold r
    rw [← integral_mul_const]
    simp only [smul_mul_assoc, one_mul]
  rw [hi, show (∫ _ : ℝ, (0 : ℝ) ^ k • (0 : ℂ) ∂(0 : Measure ℝ)) = 0 by simp,
    add_zero, mul_assoc]
  convert hk.mul_left r using 1
  funext i
  cases i <;> simp only [h, Sum.elim_inl, Sum.elim_inr, mul_smul_comm, mul_assoc]

/-- The direct polynomial comparison suffices for the spherical moment expansion. -/
def KPRankTwoTraceExpansionReductionStatement : Prop :=
  KPRankTwoPolynomialTraceStatement → KPRankTwoTraceExpansionStatement

set_option maxHeartbeats 6000000 in
/-- Reduce the moment expansion to the one-variable polynomial bound. -/
theorem kpRankTwoTraceExpansion_of_polynomialTrace : KPRankTwoTraceExpansionReductionStatement := by
  intro H K _ _ _ n _ heven hζ hc ρ J hJ s hs hcoeff hTor _ _ hopen hloc ε hε e he heK
    ν hν hn hf S hspl hsph hmet
  obtain ⟨V₀, hV₀⟩ := H K n heven hζ hc ρ J hJ s hs hcoeff hTor hopen hloc ε hε e he heK
    ν hν hn hf S hspl hsph hmet
  refine ⟨V₀, ?_⟩
  intro V hV G W _ _ τ D hτ hcomp
  dsimp only
  intro μ hμ
  obtain ⟨m, hm, I, X, U, ha, hmod, π, hπ, hd, hr⟩ := hV₀ V hV W τ D hτ hcomp μ
  exact ⟨m, hm, I, X, U, ha, hmod, π, hπ, hd, hr.toExpansion
    (fun i v hp => hp.globalLift hζ v hc ρ hJ s hs ε hε e ν hν S (X i))⟩

end Langlands.KazhdanPatterson

