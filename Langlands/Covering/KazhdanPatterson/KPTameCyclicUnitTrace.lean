import Langlands.Covering.KazhdanPatterson.KPDiscretePairPole
import Langlands.Covering.KazhdanPatterson.KPSphericalSelfPole
import Langlands.Covering.KazhdanPatterson.KPIntegralUnitNormalization
import Langlands.BaseChange.CyclicInductionKappaLiftSupercuspidalReduction
import Langlands.BaseChange.CyclicInductionKappaLiftSelfPairLFactorGlobalizationReduction
import Langlands.BaseChange.CyclicInductionDiscreteSeriesWeakInductionGlobalizationProof
import Langlands.BaseChange.CyclicInductionDiscreteSeriesTemperedProof

/-! # Vanishing of both spherical traces for cyclic induction from rank greater than one -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson
open MeasureTheory HarmonicAnalysis BaseChange _root_.Polynomial ValuativeRel

private theorem trace_zero {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {n : ℕ} [MeasurableSpace (GeneralLinear n K)]
    [BorelSpace (GeneralLinear n K)] [T2Space (GeneralLinear n K)]
    [LocallyCompactSpace (GeneralLinear n K)] [TotallyDisconnectedSpace (GeneralLinear n K)]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (μ : Measure (GeneralLinear n K)) [μ.IsHaarMeasure]
    (ρ : Representation ℂ (GeneralLinear n K) V) (hρ : IsAdmissible ρ)
    (A : Module.End ℂ V) (φ : SchwartzBruhat (GeneralLinear n K))
    (hφ : ∀ g, φ g = kpIntegralUnitFunction g)
    (hs : fixedVectors ρ (GeneralLinearGroup.integralSubgroup (Fin n) (valuation K).integer) = ⊥) :
    twistedDistribution μ ρ hρ A φ = 0 := by
  classical
  let J := GeneralLinearGroup.integralSubgroup (Fin n) (FML.ringOfIntegers K)
  have hbi : φ ∈ Hecke.TestFunction.biInvariant J J := by
    constructor
    · intro k x
      simp only [hφ, kpIntegralUnitFunction]
      exact if_congr (J.mul_mem_cancel_left k.property) rfl rfl
    · intro k x
      simp only [hφ, kpIntegralUnitFunction]
      exact if_congr (J.mul_mem_cancel_right k.property) rfl rfl
  have hz : Hecke.integratedAction μ ρ hρ.1 φ = 0 := by
    ext v
    have hv := Hecke.integratedAction_mem_fixedVectors μ ρ hρ.1 hbi v
    rw [hs] at hv
    exact hv
  rw [twistedDistribution_apply]
  refine Eq.trans (congrArg FiniteRankEnd.trace ?_) (map_zero _)
  apply Subtype.ext
  change (Hecke.integratedAction μ ρ hρ.1 φ).comp A = 0
  rw [hz, LinearMap.zero_comp]

/-- For a generic κ-lift of discrete series of rank greater than one, the two
unit functions give matching traces for every choice of Haar measures. -/
def KPTameCyclicUnitTrace : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (σ₀ : E ≃ₐ[F] E) (d m : ℕ), IsCyclicAlgebra σ₀ d → 1 < m →
    ∀ (κ : Fˣ →* Circle), Continuous κ → κ.ker = LocalClassField.normSubgroup F E →
    ∀ (b : Module.Basis (Fin d) F E) (e₀ : E), e₀ ≠ 0 →
      σ₀ e₀ = (-1) ^ (m * (d - 1)) * e₀ →
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
      (τ : Representation ℂ (GeneralLinear m E) W)
      (V : Type) [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (GeneralLinear (m * d) F) V) (hπ : IsAdmissible π)
      (A : Module.End ℂ V) (c : ℂ),
      τ.IsIrreducible → ∀ hτ : JacquetLanglands.IsSquareIntegrable τ, π.IsIrreducible →
      (∃ (r : ℕ) (hr : r + 1 = m * d) (ψ : UnitaryAdditiveCharacter F),
        Whittaker.IsGeneric ψ r
          (π.comp (GeneralLinear.reindex (R := F) (finCongr hr)).toMonoidHom)) →
      haveI := LocalFieldTopology.generalLinear_t2Space F (m * d)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_t2Space E m
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E m
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
      IsKappaLift b κ σ₀ e₀ τ hτ.isAdmissible π hπ A c →
      letI : MeasurableSpace (GeneralLinear (m * d) F) := borel _
      haveI : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
      letI : MeasurableSpace (GeneralLinear m E) := borel _
      haveI : BorelSpace (GeneralLinear m E) := ⟨rfl⟩
      ∀ (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure]
        (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure]
        (φ : SchwartzBruhat (GeneralLinear (m * d) F)) (f : SchwartzBruhat (GeneralLinear m E)),
        (∀ g, φ g = kpIntegralUnitFunction g) → (∀ g, f g = kpIntegralUnitFunction g) →
        twistedDistribution μG π hπ A φ = c * Character.distribution μH τ hτ.isAdmissible f

set_option maxHeartbeats 1800000 in
theorem kpTameCyclicUnitTrace : KPTameCyclicUnitTrace := by
  intro F _ _ _ _ _ E _ _ _ _ _ _ _ σ d m hσ hm κ hκ hker b e₀ he₀ heig W _ _ τ V _ _ π
    hπ A c hτirr hτ hπirr hgen hlift μG _ μH _ φ f hφ hf
  have : CharZero E := charZero_of_algebra (F := F)
  have hd : 0 < d := hσ.2.1 ▸ Module.finrank_pos (R := F) (M := E)
  have hm' : 0 < m := by omega
  have hL := cyclicInductionKappaLiftSelfPairLFactor_of_globalization.{0,0,0,0}
    cyclicInductionDiscreteSeriesWeakInductionGlobalization cyclicInductionDiscreteSeriesTempered
  obtain ⟨ψF, νF, ψE, νE, a, P, Q, hq, hP, hQ, hPQ⟩ :=
    hL F E σ d m hσ hm' κ hκ hker b e₀ he₀ heig W τ V π hπ A c hτirr hτ hπirr hlift
  have hpoles : ∀ k < d, (Q k).rootMultiplicity 1 ≤ 1 := by
    intro k hk
    exact kpDiscretePairPole hm' W W τ (τ.comp (entrywiseAut (σ ^ k) m).toMonoidHom)
      hτirr hτ ((CuspidalSupport.isIrreducible_comp_mulEquiv_iff τ _).mpr hτirr)
      (isSquareIntegrable_comp_continuousMulEquiv_of τ (entrywiseAutContinuous (σ ^ k) m) hτ)
      ψE νE (Q k) (hQ k hk)
  have hmult : P.rootMultiplicity 1 ≤ d := by
    have ha : a ≠ 0 := by
      rintro rfl
      have := (LocalFieldData.ofInstances E).residueCardinality_gt_one
      rw [hq, pow_zero] at this
      exact lt_irrefl _ this
    have hfac : ∀ k ∈ Finset.range d, (Q k).comp (X ^ a) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp (hPQ ▸ hP.ne_zero)
    have hsum := RankinSelberg.lPolynomialPoleOrderAtZero_prod (Finset.range d)
      (fun k => (Q k).comp (X ^ a)) hfac
    simp only [RankinSelberg.lPolynomialPoleOrderAtZero] at hsum
    rw [hPQ, hsum]
    refine le_trans (Finset.sum_le_sum (g := fun _ => 1) ?_) (by simp)
    intro k hk
    rw [RankinSelberg.rootMultiplicity_one_comp_X_pow (Q k) (Nat.cast_ne_zero.mpr ha)]
    exact hpoles k (Finset.mem_range.mp hk)
  have hπfix : fixedVectors π (GeneralLinearGroup.integralSubgroup (Fin (m*d))
      (valuation F).integer) = ⊥ := by
    by_contra hs
    have hlow := kpSphericalSelfPole (Nat.mul_pos hm' hd) V π hπirr (.inr hgen) hs ψF νF P hP
    exact (not_le.mpr (by simpa using Nat.mul_lt_mul_of_pos_right hm hd : d < m*d))
      (hlow.trans hmult)
  have hτfix : fixedVectors τ (GeneralLinearGroup.integralSubgroup (Fin m)
      (valuation E).integer) = ⊥ := by
    by_contra hs
    have h₀ := hQ 0 hd
    have he : τ.comp (entrywiseAut (σ ^ 0) m).toMonoidHom = τ := by
      ext g v
      rw [pow_zero]
      change τ (entrywiseAut (1 : E ≃ₐ[F] E) m g) v = _
      rw [entrywiseAut_one_apply]
    rw [he] at h₀
    have hlow := kpSphericalSelfPole hm' W τ hτirr (.inl hτ) hs ψE νE (Q 0) h₀
    exact (not_le.mpr hm) (hlow.trans (hpoles 0 hd))
  have := LocalFieldTopology.generalLinear_t2Space F (m * d)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
  have := LocalFieldTopology.generalLinear_t2Space E m
  have := LocalFieldTopology.generalLinear_locallyCompactSpace E m
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
  let : MeasurableSpace (GeneralLinear (m * d) F) := borel _
  have : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear m E) := borel _
  have : BorelSpace (GeneralLinear m E) := ⟨rfl⟩
  rw [trace_zero μG π hπ A φ hφ hπfix, ← twistedDistribution_one,
    trace_zero μH τ hτ.isAdmissible 1 f hf hτfix, mul_zero]

end Langlands.KazhdanPatterson
