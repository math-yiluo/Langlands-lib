import Langlands.HarmonicAnalysis.UnitConjugation.EllipticConjugatorSupport
import Langlands.HarmonicAnalysis.UnitConjugation.EllipticFourierAveragingStatement
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # From dominated central quotient truncations to an elliptic Fourier density -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Filter Function MeasureTheory Set _root_.Topology

universe u v

private theorem locallyIntegrableDensity_of_truncation
    {Q A : Type*} [TopologicalSpace Q] [T2Space Q] [SecondCountableTopology Q]
    [TopologicalSpace A] [T2Space A] [LocallyCompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace Q] [BorelSpace Q] [MeasurableSpace A] [BorelSpace A]
    (ν : Measure Q) [SFinite ν] [IsFiniteMeasureOnCompacts ν]
    (μ : Measure A) [IsFiniteMeasureOnCompacts μ]
    (K : Q × A → ℂ) (hK : Continuous K)
    (C : ℕ → Set Q) (hC : ∀ n, IsCompact (C n)) (hMono : Monotone C) (hCover : ⋃ n, C n = univ)
    (θ : A → ℂ)
    (hLim : ∀ᵐ Y ∂μ, Tendsto (fun n => ∫ q in C n, K (q, Y) ∂ν) atTop (𝓝 (θ Y)))
    (hBound : ∀ S : Set A, IsCompact S → ∃ M : A → ℝ, IntegrableOn M S μ ∧
      ∀ n, ∀ᵐ Y ∂μ.restrict S, ‖∫ q in C n, K (q, Y) ∂ν‖ ≤ M Y)
    (hOuter : ∀ f : SchwartzBruhat A, Integrable (fun q => ∫ Y, f Y * K (q, Y) ∂μ) ν) :
    LocallyIntegrable θ μ ∧ ∀ f : SchwartzBruhat A,
      (∫ q, ∫ Y, f Y * K (q, Y) ∂μ ∂ν) = ∫ Y, θ Y * f Y ∂μ := by
  let T (n : ℕ) (Y : A) := ∫ q in C n, K (q, Y) ∂ν
  have hFinite (n : ℕ) : IsFiniteMeasure (ν.restrict (C n)) :=
    isFiniteMeasure_restrict.mpr (hC n).measure_ne_top
  have hMeas (n : ℕ) : AEStronglyMeasurable (T n) μ := by
    have := hFinite n
    have hSwap : Continuous (fun p : A × Q => K (p.2, p.1)) := hK.comp continuous_swap
    exact hSwap.measurable.aestronglyMeasurable.integral_prod_right'
  have hθ : AEStronglyMeasurable θ μ := aestronglyMeasurable_of_tendsto_ae atTop hMeas hLim
  refine ⟨locallyIntegrable_iff.mpr ?_, fun f => ?_⟩
  · intro S hS
    obtain ⟨M, hM, hbound⟩ := hBound S hS
    refine Integrable.mono hM hθ.restrict ?_
    filter_upwards [hLim.filter_mono ae_restrict_le, ae_all_iff.mpr hbound] with Y hY hb
    exact (le_of_tendsto hY.norm (Eventually.of_forall hb)).trans (le_abs_self _)
  · let S := tsupport (f : A → ℂ)
    have hS : IsCompact S := f.hasCompactSupport
    obtain ⟨b, hb⟩ := hS.exists_bound_of_continuousOn f.continuous.continuousOn
    obtain ⟨M, hM, hbound⟩ := hBound S hS
    have hDCT : Tendsto (fun n => ∫ Y in S, T n Y * f Y ∂μ) atTop
        (𝓝 (∫ Y in S, θ Y * f Y ∂μ)) := by
      apply tendsto_integral_of_dominated_convergence (fun Y => |M Y| * |b|)
      · intro n
        exact (hMeas n).restrict.mul f.continuous.measurable.aestronglyMeasurable
      · exact hM.abs.mul_const _
      · intro n
        filter_upwards [hbound n, ae_restrict_mem hS.isClosed.measurableSet] with Y hY hYS
        rw [norm_mul]
        exact mul_le_mul (hY.trans (le_abs_self _)) ((hb Y hYS).trans (le_abs_self _))
          (norm_nonneg _) (abs_nonneg _)
      · filter_upwards [hLim.filter_mono ae_restrict_le] with Y hY using hY.mul_const (f Y)
    have hEqInt (h : A → ℂ) : (∫ Y in S, h Y * f Y ∂μ) = ∫ Y, h Y * f Y ∂μ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro Y hY
      have hz : f Y = 0 := notMem_support.mp fun h => hY (subset_tsupport _ h)
      rw [hz, mul_zero]
    simp_rw [hEqInt] at hDCT
    let J (p : Q × A) := f p.2 * K p
    have hJ : Continuous J := (f.continuous.comp continuous_snd).mul hK
    have hFubini (n : ℕ) :
        (∫ q in C n, ∫ Y, f Y * K (q, Y) ∂μ ∂ν) = ∫ Y, T n Y * f Y ∂μ := by
      have := hFinite n
      have hi : Integrable J ((ν.restrict (C n)).prod μ) := by
        have hsub : support J ⊆ univ ×ˢ S := by
          intro p hp
          have hfp : p.2 ∈ support (f : A → ℂ) :=
            (mul_ne_zero_iff.mp (mem_support.mp hp)).1
          exact ⟨mem_univ _, subset_tsupport _ hfp⟩
        apply (integrableOn_iff_integrable_of_support_subset hsub).mp
        rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ, Measure.prod_restrict]
        exact hJ.continuousOn.integrableOn_compact ((hC n).prod hS)
      calc
        _ = ∫ p, J p ∂(ν.restrict (C n)).prod μ := (integral_prod J hi).symm
        _ = ∫ Y, ∫ q in C n, f Y * K (q, Y) ∂ν ∂μ := integral_prod_symm J hi
        _ = _ := by
          apply integral_congr_ae
          filter_upwards with Y
          rw [integral_const_mul, mul_comm]
    have hOuterLim := tendsto_setIntegral_of_monotone
      (μ := ν) (fun n => (hC n).isClosed.measurableSet) hMono
      ((hOuter f).integrableOn (s := ⋃ n, C n))
    rw [hCover, setIntegral_univ] at hOuterLim
    exact tendsto_nhds_unique hOuterLim (by simpa only [hFubini] using hDCT)

/-- Almost everywhere convergence and local domination of compact truncations
suffice for the elliptic Fourier averaging theorem. -/
def EllipticFourierTruncationReductionStatement : Prop :=
  (∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A],
    haveI := IsModuleTopology.isTopologicalRing F A
    let Q := Aˣ ⧸ Subgroup.center Aˣ
    ∀ [MeasurableSpace Q] [BorelSpace Q] (ν : Measure Q) [ν.IsHaarMeasure]
      (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B)
      (μ : AdditiveHaarMeasure A) (X : A), X ∈ regularSet F A → IsEllipticElement X →
      ∀ (g : SchwartzBruhat A),
        support (g : A → ℂ) ⊆ conjugationSaturation
          {Y | Y ∈ regularSet F A ∧ Y * X = X * Y ∧ IsEllipticElement Y} →
        ∃ (C : ℕ → Set Q), (∀ n, IsCompact (C n)) ∧ Monotone C ∧ (⋃ n, C n) = univ ∧
          ∃ θ : A → ℂ,
            let avg (n : ℕ) (Y : A) := ∫ q in C n,
              pairingFourierSB ψ hB.isSymm hB.nondegenerate μ g
                (centralQuotientConjugation F q Y) ∂ν
            (∀ᵐ Y ∂μ.measure, Tendsto (fun n => avg n Y) atTop (𝓝 (θ Y))) ∧
            ∀ S : Set A, IsCompact S → ∃ M : A → ℝ, IntegrableOn M S μ.measure ∧
              ∀ n, ∀ᵐ Y ∂μ.measure.restrict S, ‖avg n Y‖ ≤ M Y) →
  EllipticFourierAveragingStatement.{u, v}

/-- The compact truncation criterion for a continuous bounded weight on the
central quotient. -/
theorem ellipticFourierWeightedTruncationReduction
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A] :
    haveI := IsModuleTopology.isTopologicalRing F A
    let Q := Aˣ ⧸ Subgroup.center Aˣ
    ∀ [MeasurableSpace Q] [BorelSpace Q] (ν : Measure Q) [ν.IsHaarMeasure]
      (w : Q → ℂ), Continuous w → (∀ q, ‖w q‖ ≤ 1) →
      ∀ (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B)
      (μ : AdditiveHaarMeasure A) (X : A) (g : SchwartzBruhat A),
      support (g : A → ℂ) ⊆ conjugationSaturation
        {Y | Y ∈ regularSet F A ∧ Y * X = X * Y ∧ IsEllipticElement Y} →
      let gHat := pairingFourierSB ψ hB.isSymm hB.nondegenerate μ g
      let kernel (q : Q) (Y : A) := w q * gHat (centralQuotientConjugation F q Y)
      (∃ (C : ℕ → Set Q), (∀ n, IsCompact (C n)) ∧ Monotone C ∧ (⋃ n, C n) = univ ∧
        ∃ θ : A → ℂ,
          let avg (n : ℕ) (Y : A) := ∫ q in C n, kernel q Y ∂ν
          (∀ᵐ Y ∂μ.measure, Tendsto (fun n => avg n Y) atTop (𝓝 (θ Y))) ∧
          ∀ S : Set A, IsCompact S → ∃ M : A → ℝ, IntegrableOn M S μ.measure ∧
            ∀ n, ∀ᵐ Y ∂μ.measure.restrict S, ‖avg n Y‖ ≤ M Y) →
      (∀ f : SchwartzBruhat A, Integrable (fun q => ∫ Y, f Y * kernel q Y ∂μ.measure) ν) ∧
        ∃ θ : A → ℂ, LocallyIntegrable θ μ.measure ∧ ∀ f : SchwartzBruhat A,
          (∫ q, ∫ Y, f Y * kernel q Y ∂μ.measure ∂ν) = ∫ Y, θ Y * f Y ∂μ.measure := by
  intro Q _ _ ν _ W hW hWNorm ψ B hB μ X g hg gHat kernel h
  have : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  have : T2Space A := t2Space_of_finiteDimensional F A
  have : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  have : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  have hv := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  have : T2Space Aˣ := hv.isEmbedding.t2Space
  have : LocallyCompactSpace Aˣ := hv.locallyCompactSpace
  have : SecondCountableTopology Aˣ := hv.isEmbedding.secondCountableTopology
  have : SecondCountableTopology Q :=
    (QuotientGroup.isOpenQuotientMap_mk (N := Subgroup.center Aˣ)).secondCountableTopology
  have hcZ : IsClosed (Subgroup.center Aˣ : Set Aˣ) := by
    have hset : (Subgroup.center Aˣ : Set Aˣ) = ⋂ a : Aˣ, {b | a * b = b * a} := by
      ext b
      simp [Subgroup.mem_center_iff]
    rw [hset]
    exact isClosed_iInter fun a => isClosed_eq (continuous_const.mul continuous_id)
      (continuous_id.mul continuous_const)
  have : T1Space Q := QuotientGroup.t1Space_iff.mpr hcZ
  let K₀ (p : Q × A) := pairingFourierSB ψ hB.isSymm hB.nondegenerate μ g
    (centralQuotientConjugation F p.1 p.2)
  let K (p : Q × A) := W p.1 * K₀ p
  have hK₀ : Continuous K₀ := (pairingFourierSB ψ hB.isSymm hB.nondegenerate μ g).continuous.comp
    (continuous_centralQuotientConjugation F)
  have hK : Continuous K := (hW.comp continuous_fst).mul hK₀
  have hgEll : support (g : A → ℂ) ⊆ {x | x ∈ regularSet F A ∧ IsEllipticElement x} := by
    intro y hy
    obtain ⟨u, z, hz, rfl⟩ := mem_conjugationSaturation_iff.mp (hg hy)
    exact ⟨(conj_mem_regularSet_iff F u z).2 hz.1, (isEllipticElement_conj_iff u z).2 hz.2.2⟩
  have hOuter (f : SchwartzBruhat A) :
      Integrable (fun q => ∫ Y, f Y * K (q, Y) ∂μ.measure) ν := by
    have h₀ := integrable_ellipticFourierAverage F A ν ψ B hB μ g hgEll f
    convert h₀.bdd_mul hW.aestronglyMeasurable (ae_of_all _ hWNorm) using 1
    funext q
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun Y => mul_left_comm (f Y) (W q) (K₀ (q, Y))
  refine ⟨hOuter, ?_⟩
  obtain ⟨C, hC, hMono, hCover, θ, hLim, hBound⟩ := h
  exact ⟨θ, locallyIntegrableDensity_of_truncation ν μ.measure K hK C hC hMono hCover θ
    hLim hBound hOuter⟩

theorem ellipticFourierTruncationReduction : EllipticFourierTruncationReductionStatement.{u, v} := by
  intro h F _ _ _ _ _ A _ _ _ _ _ _ _ _
  have : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  dsimp only
  intro _ _ ν _ ψ B hB μ X hX hEll g hg
  simpa only [one_mul] using ellipticFourierWeightedTruncationReduction F A ν
    (fun _ => 1) continuous_const (fun _ => le_of_eq norm_one) ψ B hB μ X g hg
    (by simpa only [one_mul] using h F A ν ψ B hB μ X hX hEll g hg)

end Langlands.HarmonicAnalysis.UnitConjugation
