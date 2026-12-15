import Langlands.Covering.KazhdanPatterson.KPRankOnePairDegree
import Langlands.Covering.KazhdanPatterson.KPSphericalPairDegree
import Langlands.ClassFieldTheory.Local.LocalFieldIntegerExtension
import Langlands.LocalField.SuppliedPadicExtension
import Langlands.Covering.KazhdanPatterson.KPIntegralUnitNormalization
import Langlands.BaseChange.CyclicInductionKappaLiftSupercuspidalReduction
import Langlands.BaseChange.CyclicInductionKappaLiftSelfPairLFactorGlobalizationReduction
import Langlands.BaseChange.CyclicInductionDiscreteSeriesWeakInductionGlobalizationProof
import Langlands.BaseChange.CyclicInductionDiscreteSeriesTemperedProof

/-! # Agreement on units for rank-one sources of spherical lifts -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson
open MeasureTheory HarmonicAnalysis BaseChange _root_.Polynomial ValuativeRel
open ClassFieldTheory.Local

private theorem zeroth_positive (d a : ℕ) (hd : 0 < d) (ha : a ≤ d)
    (P : ℂ[X]) (Q : ℕ → ℂ[X]) (hP : P.natDegree = d * d)
    (hQ : ∀ k < d, (Q k).natDegree ≤ 1)
    (he : P = ∏ k ∈ Finset.range d, (Q k).comp (X ^ a)) :
    0 < (Q 0).natDegree := by
  by_contra! h
  have hz := Nat.eq_zero_of_le_zero h
  apply lt_irrefl (d * d)
  calc
    d * d = P.natDegree := hP.symm
    _ ≤ ∑ k ∈ Finset.range d, ((Q k).comp (X ^ a)).natDegree := by
      rw [he]
      exact natDegree_prod_le _ _
    _ < ∑ _k ∈ Finset.range d, d := by
      refine Finset.sum_lt_sum ?_ ⟨0, Finset.mem_range.mpr hd, ?_⟩
      · intro k hk
        rw [natDegree_comp, natDegree_X_pow]
        exact (Nat.mul_le_mul_right _ (hQ k (Finset.mem_range.mp hk))).trans (by simpa using ha)
      · rw [natDegree_comp, hz, zero_mul]
        exact hd
    _ = d * d := by simp

private theorem residue_bound (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (a : ℕ) (hq : (LocalFieldData.ofInstances E).residueCardinality =
      (LocalFieldData.ofInstances F).residueCardinality ^ a) : a ≤ Module.finrank F E := by
  have hcont : Continuous (algebraMap F E) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F E)
  let _ := LocalField.valuativeExtension_of_continuous hcont
  have heq : a = localResidueDegree F E :=
    Nat.pow_right_injective (LocalFieldData.ofInstances F).residueCardinality_gt_one
      (hq.symm.trans (localResidue_card F E))
  rw [heq]
  exact Nat.le_of_dvd Module.finrank_pos
    ⟨localRamificationFactor F E, (localRamificationFactor_mul_residueDegree F E hcont).symm.trans
      (mul_comm _ _)⟩

private theorem spherical_of_trace {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {n : ℕ} [MeasurableSpace (GeneralLinear n K)]
    [BorelSpace (GeneralLinear n K)] [T2Space (GeneralLinear n K)]
    [LocallyCompactSpace (GeneralLinear n K)] [TotallyDisconnectedSpace (GeneralLinear n K)]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (μ : Measure (GeneralLinear n K)) [μ.IsHaarMeasure]
    (ρ : Representation ℂ (GeneralLinear n K) V) (hρ : IsAdmissible ρ)
    (A : Module.End ℂ V) (φ : SchwartzBruhat (GeneralLinear n K))
    (hφ : ∀ g, φ g = kpIntegralUnitFunction g)
    (hne : twistedDistribution μ ρ hρ A φ ≠ 0) :
    fixedVectors ρ (GeneralLinearGroup.integralSubgroup (Fin n) (valuation K).integer) ≠ ⊥ := by
  intro hs
  apply hne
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

/-- Two generic cyclic lifts from rank one with nonzero twisted spherical
traces have sources with the same scalar action on units. -/
def KPTameCyclicUnitTraceUnique : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (σ₀ : E ≃ₐ[F] E) (d : ℕ), IsCyclicAlgebra σ₀ d →
    ∀ (κ : Fˣ →* Circle), Continuous κ → κ.ker = LocalClassField.normSubgroup F E →
    ∀ (b : Module.Basis (Fin d) F E) (e₀ : E), e₀ ≠ 0 →
      σ₀ e₀ = (-1) ^ (1 * (d - 1)) * e₀ →
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
      (τ : Representation ℂ (GeneralLinear 1 E) W)
      (V : Type) [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (GeneralLinear (1 * d) F) V) (hπ : IsAdmissible π)
      (A : Module.End ℂ V) (c : ℂ),
      τ.IsIrreducible → ∀ hτ : JacquetLanglands.IsSquareIntegrable τ, π.IsIrreducible →
      (∃ (r : ℕ) (hr : r + 1 = 1 * d) (ψ : UnitaryAdditiveCharacter F),
        Whittaker.IsGeneric ψ r
          (π.comp (GeneralLinear.reindex (R := F) (finCongr hr)).toMonoidHom)) →
      haveI := LocalFieldTopology.generalLinear_t2Space F (1 * d)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (1 * d)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (1 * d)
      haveI := LocalFieldTopology.generalLinear_t2Space E 1
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E 1
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E 1
      IsKappaLift b κ σ₀ e₀ τ hτ.isAdmissible π hπ A c →
    ∀ (W' : Type) [AddCommGroup W'] [Module ℂ W']
      (τ' : Representation ℂ (GeneralLinear 1 E) W')
      (V' : Type) [AddCommGroup V'] [Module ℂ V']
      (π' : Representation ℂ (GeneralLinear (1 * d) F) V') (hπ' : IsAdmissible π')
      (A' : Module.End ℂ V') (c' : ℂ),
      τ'.IsIrreducible → ∀ hτ' : JacquetLanglands.IsSquareIntegrable τ', π'.IsIrreducible →
      (∃ (r : ℕ) (hr : r + 1 = 1 * d) (ψ : UnitaryAdditiveCharacter F),
        Whittaker.IsGeneric ψ r
          (π'.comp (GeneralLinear.reindex (R := F) (finCongr hr)).toMonoidHom)) →
      IsKappaLift b κ σ₀ e₀ τ' hτ'.isAdmissible π' hπ' A' c' →
      letI : MeasurableSpace (GeneralLinear (1 * d) F) := borel _
      haveI : BorelSpace (GeneralLinear (1 * d) F) := ⟨rfl⟩
      ∀ (μG : Measure (GeneralLinear (1 * d) F)) [μG.IsHaarMeasure]
        (φ : SchwartzBruhat (GeneralLinear (1 * d) F)),
        (∀ g, φ g = kpIntegralUnitFunction g) →
        twistedDistribution μG π hπ A φ ≠ 0 → twistedDistribution μG π' hπ' A' φ ≠ 0 →
        ∀ x : GeneralLinear 1 E, (determinantOrder E 1 x).toAdd = 0 →
          ∃ a : ℂ, (∀ v, τ x v = a • v) ∧ ∀ w, τ' x w = a • w

set_option maxHeartbeats 2200000 in
theorem kpTameCyclicUnitTraceUnique : KPTameCyclicUnitTraceUnique := by
  intro F _ _ _ _ _ E _ _ _ _ _ _ _ σ d hσ κ hκ hker b e₀ he₀ heig W _ _ τ V _ _ π hπ A c
    hτirr hτ hπirr hgen hlift W' _ _ τ' V' _ _ π' hπ' A' c' hτirr' hτ' hπirr' hgen' hlift'
    μG _ φ hφ hne hne'
  have : CharZero E := charZero_of_algebra (F := F)
  have hd : 0 < d := hσ.2.1 ▸ Module.finrank_pos (R := F) (M := E)
  have := LocalFieldTopology.generalLinear_t2Space F (1 * d)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (1 * d)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (1 * d)
  let : MeasurableSpace (GeneralLinear (1 * d) F) := borel _
  have : BorelSpace (GeneralLinear (1 * d) F) := ⟨rfl⟩
  have hs := spherical_of_trace μG π hπ A φ hφ hne
  have hs' := spherical_of_trace μG π' hπ' A' φ hφ hne'
  obtain ⟨hτd, hπd, B, z, hliftd⟩ := cyclicInductionKappaLiftContragredient F E σ d 1 hσ
    zero_lt_one κ hκ hker b e₀ he₀ heig W' τ' hτ'.isAdmissible V' π' hπ' A' c' hτirr' hπirr' hlift'
  have hτdi := CompactSplitting.isIrreducible_smoothContragredient (LevelZero.compactOpen_cofinal 1)
    τ' hτ'.isAdmissible hτirr'
  have hπdi := CompactSplitting.isIrreducible_smoothContragredient
    (LevelZero.compactOpen_cofinal (1*d)) π' hπ' hπirr'
  have hPair := cyclicInductionDiscreteSeriesPairLFactor_of_inputs.{0,0,0,0,0,0}
    cyclicInductionDiscreteSeriesWeakInductionGlobalization
    cyclicInductionDiscreteSeriesWeakInductionGlobalization
    cyclicInductionDiscreteSeriesTempered cyclicInductionDiscreteSeriesTempered
  obtain ⟨ψF, νF, ψE, νE, a, P, Q, hq, hP, hQ, hPQ⟩ :=
    hPair F E σ d 1 1 hσ zero_lt_one zero_lt_one κ hκ hker b e₀ e₀ he₀ he₀ heig heig
      W τ (SmoothDual τ') (smoothContragredient τ') V π hπ A c (SmoothDual π')
      (smoothContragredient π') hπd B z hτirr hτ hτdi (isSquareIntegrable_smoothContragredient hτ')
      hπirr hπdi hlift hliftd
  have hdeg : P.natDegree = d * d := by
    simpa only [one_mul] using kpSphericalPairDegree (Nat.mul_pos zero_lt_one hd)
      V V' π π' hgen hgen' hs hs' ψF νF P hP
  have hconj (k : ℕ) (hk : k < d) : AllField.RankinSelberg.IsPadicRankLPolynomial ψE νE τ
      (smoothContragredient (τ'.comp (entrywiseAut (σ ^ k) 1).toMonoidHom)) (Q k) := by
    have e := (smoothContragredientCompEquiv τ' (entrywiseAutContinuous (σ ^ k) 1)).symm
    rw [entrywiseAutContinuous_toMonoidHom] at e
    exact (AllField.RankinSelberg.IsPadicRankLPolynomial.congr_equiv
      (Representation.Equiv.refl τ) e).mp (hQ k hk)
  have hsmall (k : ℕ) (hk : k < d) : (Q k).natDegree ≤ 1 := by
    have hsq := isSquareIntegrable_comp_continuousMulEquiv_of τ'
      (entrywiseAutContinuous (σ ^ k) 1) hτ'
    exact (kpRankOnePairDegree W W' τ (τ'.comp (entrywiseAut (σ ^ k) 1).toMonoidHom)
      hτirr hτ.isAdmissible ((CuspidalSupport.isIrreducible_comp_mulEquiv_iff τ' _).mpr hτirr')
      hsq.isAdmissible ψE νE (Q k) (hconj k hk)).1
  have ha := (residue_bound F E a hq).trans hσ.2.1.le
  have hpos := zeroth_positive d a hd ha P Q hdeg hsmall hPQ
  have h₀ := hconj 0 hd
  have he : τ'.comp (entrywiseAut (σ ^ 0) 1).toMonoidHom = τ' := by
    ext g v
    rw [pow_zero]
    change τ' (entrywiseAut (1 : E ≃ₐ[F] E) 1 g) v = _
    rw [entrywiseAut_one_apply]
  rw [he] at h₀
  exact (kpRankOnePairDegree W W' τ τ' hτirr hτ.isAdmissible hτirr' hτ'.isAdmissible
    ψE νE (Q 0) h₀).2 hpos

end Langlands.KazhdanPatterson
