import Langlands.HarmonicAnalysis.UnitConjugation.EllipticFourierCartanDomination
import Langlands.HarmonicAnalysis.UnitConjugation.EllipticFourierTruncationReduction
import Langlands.HarmonicAnalysis.UnitConjugation.RegularCartanLogMajorant

/-! # Elliptic Fourier averaging from the normalized orbital bound -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Filter Function IdempotentCentralizer MeasureTheory QuotientIntegration Set
open LinearHaarScaling.Internal (absE)
open scoped _root_.Topology

universe u v

/-- Bounded normalized orbital integrals imply the elliptic Fourier
averaging theorem for semisimple local algebras. -/
def EllipticFourierAveragingFromNormalizedBoundStatement : Prop :=
  NormalizedCartanOrbitalBoundStatement.{u, v} → EllipticFourierAveragingStatement.{u, v}

set_option maxHeartbeats 1200000 in
theorem ellipticFourierWeightedAveragingFromNormalizedBound
    (hNorm : NormalizedCartanOrbitalBoundStatement.{u, v}) :
    EllipticFourierWeightedAveragingStatement.{u, v} := by
  classical
  intro F _ _ _ _ _ A _ _ _ _ _ _ _ _
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  let Q := Aˣ ⧸ Subgroup.center Aˣ
  change ∀ [MeasurableSpace Q] [BorelSpace Q], _
  intro _ _ ν _ W hW hWNorm V hV hVOne hWShift ψ B hB μ X _ _ g hg
  apply ellipticFourierWeightedTruncationReduction F A ν W hW hWNorm ψ B hB μ X g hg
  let f := pairingFourierSB ψ hB.isSymm hB.nondegenerate μ g
  have : T2Space A := t2Space_of_finiteDimensional F A
  rcases subsingleton_or_nontrivial A with hA | hA
  · have : Subsingleton Aˣ := Units.val_injective.subsingleton
    have : Subsingleton Q := QuotientGroup.mk_surjective.subsingleton
    let a := ∫ q : Q, W q * f (centralQuotientConjugation F q (0 : A)) ∂ν
    have hEq (Y : A) : (∫ q : Q in univ, W q * f (centralQuotientConjugation F q Y) ∂ν) = a := by
      rw [setIntegral_univ, Subsingleton.elim Y 0]
    have hCover : (⋃ _ : ℕ, (univ : Set Q)) = univ :=
      eq_univ_of_forall fun q => mem_iUnion.2 ⟨0, mem_univ q⟩
    refine ⟨fun _ => univ, fun _ => isCompact_univ, fun _ _ _ => Subset.rfl, hCover,
      fun _ => a, ?_, ?_⟩
    · filter_upwards with Y
      change Tendsto (fun _ : ℕ => ∫ q : Q in univ,
        W q * f (centralQuotientConjugation F q Y) ∂ν) atTop (𝓝 a)
      rw [hEq Y]
      exact tendsto_const_nhds
    · intro S hS
      have : IsFiniteMeasure (μ.measure.restrict S) :=
        isFiniteMeasure_restrict.mpr hS.measure_ne_top
      refine ⟨fun _ => ‖a‖, integrable_const _, fun _ => ?_⟩
      filter_upwards with Y
      change ‖∫ q : Q in univ, W q * f (centralQuotientConjugation F q Y) ∂ν‖ ≤ ‖a‖
      rw [hEq Y]
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : NormedRing A := leftRegularNormedRing (Module.finBasis F A)
  let : NormedAlgebra F A := leftRegularNormedAlgebra (Module.finBasis F A)
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : ProperSpace A := FiniteDimensional.proper F A
  let D := unitQuotientNormExhaustion (Subgroup.center Aˣ)
  let T (n : ℕ) (Y : A) := ∫ q in D n, W q * f (centralQuotientConjugation F q Y) ∂ν
  let Δ (Y : A) := (absE (adjointEta F Y)).toReal
  have hgE : support (g : A → ℂ) ⊆ {Y | IsEllipticElement Y} := by
    intro Y hY
    obtain ⟨w, Z, hZ, rfl⟩ := mem_conjugationSaturation_iff.mp (hg hY)
    exact (isEllipticElement_conj_iff w Z).2 hZ.2.2
  obtain ⟨I, hI, hCover⟩ := finiteRegularCartanClasses F A
  let ι := {x // x ∈ I}
  let C (i : ι) := Subalgebra.centralizer F ({i.val} : Set A)
  have hCartan (i : ι) : ∀ a b : C i, a * b = b * a :=
    (regularCentralizerStructure F A i.val (hI _ i.property)).2.2.1
  have hRepr (Y : A) (hY : Y ∈ regularSet F A) :
      ∃ (i : ι) (y : C i) (w : Aˣ), conjugationHomeomorph w (y : A) = Y := by
    obtain ⟨x, ⟨hx, w, hw⟩, _⟩ := hCover Y hY
    let i : ι := ⟨x, hx⟩
    let y : C i := ⟨conjugationHomeomorph w Y, (mem_centralizer_singleton_iff F).2 hw⟩
    refine ⟨i, y, w⁻¹, ?_⟩
    change conjugationHomeomorph w⁻¹ (conjugationHomeomorph w Y) = Y
    rw [← conjugationHomeomorph_mul, inv_mul_cancel, conjugationHomeomorph_one]
  have hUniform (S : Set A) (hS : IsCompact S) :
      ∃ (M : ℝ) (m : ℕ), 0 ≤ M ∧ ∀ Y ∈ S, Y ∈ regularSet F A →
        ∃ d, ∀ n, T n Y = T (min n d) Y ∧
          ‖T n Y‖ ≤ M * (1 + |Real.log (Δ Y)|) ^ m / Real.sqrt (Δ Y) := by
    have hEach (i : ι) :
        ∃ (M : ℝ) (m : ℕ), 0 ≤ M ∧
        ∀ Y ∈ S, Y ∈ regularSet F A →
        ∀ (y : C i) (w : Aˣ), conjugationHomeomorph w (y : A) = Y →
          ∃ d, ∀ n, T n Y = T (min n d) Y ∧
            ‖T n Y‖ ≤ M * (1 + |Real.log (Δ Y)|) ^ m / Real.sqrt (Δ Y) := by
      have : IsReduced (C i) :=
        (regularCentralizerStructure F A i.val (hI _ i.property)).2.2.2
      obtain ⟨K, hK, hParam⟩ := exists_compact_cartanParameters F (C i) (hCartan i) S hS
      let S' := S ∪ (Subtype.val : C i → A) '' K
      have hS' : IsCompact S' := hS.union (hK.image continuous_subtype_val)
      obtain ⟨M, m, hM, hBound⟩ :=
        ellipticFourierWeightedCartanDomination hNorm F A ν W hW hWNorm V hV hVOne hWShift
          ψ B hB μ g hgE i.val (hI _ i.property) S' hS'
      refine ⟨M, m, hM, fun Y hYS hY y w hw => ?_⟩
      have hY' : conjugationHomeomorph w (y : A) ∈ S := hw ▸ hYS
      have hyS : (y : A) ∈ S' := Or.inr ⟨y, hParam y w hY', rfl⟩
      have hYreg : conjugationHomeomorph w (y : A) ∈ regularSet F A := hw ▸ hY
      have hy : (y : A) ∈ regularSet F A := (conj_mem_regularSet_iff F w _).1 hYreg
      exact hBound y.val hyS hy ((mem_centralizer_singleton_iff F).1 y.property) Y
        (Or.inl hYS) ⟨w, hw⟩
    choose M m hM hBound using hEach
    let B' : ℝ := ∑ i : ι, M i
    let d' : ℕ := ∑ i : ι, m i
    have hB' : 0 ≤ B' := Finset.sum_nonneg fun i _ => hM i
    refine ⟨B', d', hB', fun Y hYS hY => ?_⟩
    obtain ⟨i, y, w, hw⟩ := hRepr Y hY
    obtain ⟨d, hd⟩ := hBound i Y hYS hY y w hw
    have hMi : M i ≤ B' := Finset.single_le_sum (fun j _ => hM j) (Finset.mem_univ i)
    have hmi : m i ≤ d' := Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
    have hLog : 1 ≤ 1 + |Real.log (Δ Y)| := le_add_of_nonneg_right (abs_nonneg _)
    have hPow := pow_le_pow_right₀ hLog hmi
    refine ⟨d, fun n => ⟨(hd n).1, (hd n).2.trans ?_⟩⟩
    exact div_le_div_of_nonneg_right
      (mul_le_mul hMi hPow (pow_nonneg (zero_le_one.trans hLog) _) hB') (Real.sqrt_nonneg _)
  have hStable (Y : A) (hY : Y ∈ regularSet F A) :
      ∃ d, ∀ n, d ≤ n → T n Y = T d Y := by
    obtain ⟨M, m, hM, hD⟩ := hUniform {Y} isCompact_singleton
    obtain ⟨d, hd⟩ := hD Y (mem_singleton Y) hY
    exact ⟨d, fun n hn => by simpa only [min_eq_right hn] using (hd n).1⟩
  let θ (Y : A) : ℂ := if hY : Y ∈ regularSet F A then T (hStable Y hY).choose Y else 0
  have hReg := regularSetConull F A μ.measure
  refine ⟨D, D.isCompact, (fun _ _ h => D.subset h), D.iUnion_eq, θ, ?_, ?_⟩
  · filter_upwards [hReg] with Y hY
    change Tendsto (fun n => T n Y) atTop (𝓝 (θ Y))
    rw [show θ Y = T (hStable Y hY).choose Y from dite_eq_left hY]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (hStable Y hY).choose] with n hn
    exact ((hStable Y hY).choose_spec n hn).symm
  · intro S hS
    obtain ⟨M, m, hM, hSBound⟩ := hUniform S hS
    have hLocal := locallyIntegrable_cartanLogMajorant_of_normalizedBound F hNorm μ.measure m
    have hInt := hLocal.integrableOn_isCompact hS
    refine ⟨fun Y => M * (1 + |Real.log (Δ Y)|) ^ m / Real.sqrt (Δ Y), ?_, fun n => ?_⟩
    · simpa only [Δ, mul_div_assoc, IntegrableOn] using hInt.const_mul M
    · filter_upwards [hReg.filter_mono ae_restrict_le, ae_restrict_mem hS.isClosed.measurableSet]
        with Y hY hYS
      obtain ⟨d, hd⟩ := hSBound Y hYS hY
      exact (hd n).2

theorem ellipticFourierAveragingFromNormalizedBound :
    EllipticFourierAveragingFromNormalizedBoundStatement.{u, v} := by
  intro hNorm F _ _ _ _ _ A _ _ _ _ _ _ _ _
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  let Q := Aˣ ⧸ Subgroup.center Aˣ
  change ∀ [MeasurableSpace Q] [BorelSpace Q], _
  intro _ _ ν _ ψ B hB μ X hX hEll g hg
  simpa only [one_mul] using
    ellipticFourierWeightedAveragingFromNormalizedBound hNorm F A ν
      (fun _ => 1) continuous_const (fun _ => le_of_eq norm_one)
      univ isOpen_univ (mem_univ _) (fun _ _ _ => rfl) ψ B hB μ X hX hEll g hg

end Langlands.HarmonicAnalysis.UnitConjugation
