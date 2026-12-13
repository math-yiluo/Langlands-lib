import Langlands.Representation.RealReductive.CommonCompactTrace
import Langlands.Representation.RealReductive.EquivariantTestSmoothing
import Langlands.Representation.RealReductive.EquivariantTestCutoff
import Langlands.Representation.RealReductive.TemperedCharacterTraceOrderZeroReductionStatement
import Langlands.Representation.RealReductive.ZeroGroupHarishChandraModule
import Langlands.Representation.RealReductive.ZeroReductiveRegularCharacter
import Langlands.Representation.RealReductive.DiscreteSeriesRegularCharacterReductionProof
import Langlands.Representation.RealReductive.TemperedLpXiProof
import Langlands.Representation.RealReductive.XiSquareWeightIntegrable

noncomputable section

open MeasureTheory Langlands.Archimedean Langlands.Analysis
open scoped ContDiff Manifold InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive

open RealReductiveGroup

universe u v w

private theorem pair_difference {H : Type*} [MeasurableSpace H] {μ : Measure H} {n : ℕ}
    {f Θ : H → ℂ} (c : Fin n → H → ℂ) (h : Integrable (fun g => f g * Θ g) μ)
    (hc : ∀ i, Integrable (fun g => f g * c i g) μ) :
    Integrable (fun g => f g * (Θ g - ∑ i, c i g)) μ ∧
      (∫ g, f g * (Θ g - ∑ i, c i g) ∂μ) =
        (∫ g, f g * Θ g ∂μ) - ∑ i, ∫ g, f g * c i g ∂μ := by
  have hs := integrable_finsetSum Finset.univ (fun i _ => hc i)
  simp only [mul_sub, Finset.mul_sum]
  exact ⟨h.sub hs, by rw [integral_sub h hs, integral_finsetSum _ (fun i _ => hc i)]⟩

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]


/-- The order-zero trace identity follows from the character weight estimate. -/
theorem temperedCharacterTraceOrderZeroReduction :
    TemperedCharacterTraceOrderZeroReductionStatement.{u,v,w} R := by
  intro hw hR d μ hμ π χ Θ hirr ht hχ hΘ f hf hfin hnu
  let := hμ
  let := hirr.1
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := moduleNormedRing_completeSpace 𝔸
  let := (R.zeroReductive hR).expChartedSpace
  let := (R.zeroReductive hR).lieGroup ∞
  let : T2Space G := R.t2Space
  let := R.secondCountableTopology_zeroGroup
  let := R.locallyCompactSpace_zeroGroup
  let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  have hχc := continuous_splitCharacter_of_action (R := R) π χ (by simpa using hχ)
  have ha := R.isAdmissible_of_isIrreducible_of_scalar hR π hirr ht.1
    (fun a => (↑((χ a)⁻¹) : ℂ)) hχ
  have hxi := (temperedLpXi 𝔸 G R hR μ hμ d π hirr ha).mp ht
  -- A smooth test on the zero group can be used in the distributional identity.
  have htest (F : R.zeroGroup → ℂ)
      (hs : ContMDiff 𝓘(ℝ, (R.zeroReductive hR).lieAlgebra) 𝓘(ℝ, ℂ) ∞ F)
      (hc : HasCompactSupport F) : R.extendTestFunction hR χ F ∈ TestFunction R χ := by
    apply R.extendTestFunction_mem_testFunction hR χ hχc
    exact ((R.zeroReductive hR).mem_testFunction_of_fullSlice (R.zeroGroup_zeroReductive hR)
      (R.zeroReductive_lieSplitComponent hR)).mpr ⟨hs, hc⟩
  have hext (F : R.zeroGroup → ℂ) (x : R.zeroGroup) :
      R.extendTestFunction hR χ F (x : G) = F x := congrFun (R.extendTestFunction_restrict hR χ F) x
  have hloc : LocallyIntegrable Θ μ := by
    refine locallyIntegrable_of_integrable_bump_mul (E := (R.zeroReductive hR).lieAlgebra)
      fun φ hφ hc => ?_
    have hs : ContMDiff 𝓘(ℝ, (R.zeroReductive hR).lieAlgebra) 𝓘(ℝ, ℂ) ∞
        (fun x => (φ x : ℂ)) := Complex.ofRealCLM.contDiff.contMDiff.comp hφ
    simpa only [hext] using hΘ.2.1 _ (htest _ hs (hc.comp_left Complex.ofReal_zero))
  -- Absolute convergence for the character and the diagonal coefficients.
  let C (r : ℝ) := (HarishChandraSchwartz.nu (fun g : R.zeroGroup => sphericalXi d (g : G))
    (fun g => R.cartanLength (g : G)) r f).toReal
  let W (r : ℝ) (g : R.zeroGroup) := sphericalXi d (g : G) * (1 + R.cartanLength (g : G)) ^ (-r)
  have hb (r : ℝ) (hr : 0 ≤ r) (g : R.zeroGroup) : ‖f g‖ ≤ C r * W r g :=
    HarishChandraSchwartz.norm_le_of_nu (fun x : R.zeroGroup => sphericalXi_pos d (x : G))
      (fun x => R.cartanLength_nonneg (x : G)) (hnu r hr).ne g
  have hi : Integrable (fun g => f g * Θ g) μ := by
    obtain ⟨r, hr, hI⟩ := hw hR d μ hμ π χ Θ hirr ht hχ hΘ
    refine (hI.norm.const_mul (C r)).mono' (hf.aestronglyMeasurable.mul hloc.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun g => ?_)
    change ‖f g * Θ g‖ ≤ C r * ‖Θ g * (W r g : ℂ)‖
    have hW : 0 ≤ W r g := mul_nonneg (sphericalXi_pos d (g : G)).le
      (Real.rpow_nonneg (by linarith [R.cartanLength_nonneg (g : G)]) _)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hW]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_right (hb r hr g) (norm_nonneg (Θ g))
  let j := Subgroup.inclusion R.maximalCompact_le_zeroGroup
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  obtain ⟨E, η, hE, hc, hcont, he, hfE⟩ := OrderZero.translate_space j hj hf hfin
  obtain ⟨n, v, ho, hstable, hK, hcomp⟩ := OrderZero.common_trace
    R.maximalCompact_le_zeroGroup μ π η hc ha
  let c (i : Fin n) (g : R.zeroGroup) := ⟪v i, π.action (g : G) (v i)⟫_ℂ
  have hcc (i : Fin n) : Continuous (c i) := continuous_coefficient R π (v i) (v i)
  have hdiag (i : Fin n) : Integrable (fun g => f g * c i g) μ := by
    obtain ⟨r₀, hI⟩ := xiSquareWeightIntegrable (R := R) d μ hμ
    let r := max r₀ 0
    obtain ⟨B, -, hB⟩ := hxi.exists_nonneg_norm_coefficient_le (hK i) (hK i)
    refine ((hI r (le_max_left _ _)).const_mul (C r * B)).mono'
      (hf.mul (hcc i)).aestronglyMeasurable (Filter.Eventually.of_forall fun g => ?_)
    rw [norm_mul]
    have hfg := hb r (le_max_right _ _) g
    apply (mul_le_mul hfg (hB g) (norm_nonneg _) ((norm_nonneg _).trans hfg)).trans_eq
    unfold W
    ring
  refine ⟨hi, n, v, ho, hstable, hK, hdiag, ?_⟩
  -- Compare the two distributions on all equivariant realizations of E.
  let D (g : R.zeroGroup) := Θ g - ∑ i, c i g
  have hd : LocallyIntegrable D μ := hloc.sub
    (continuous_finsetSum _ (fun i _ => hcc i)).locallyIntegrable
  obtain ⟨hiD, hdiff⟩ := pair_difference c hi hdiag
  apply sub_eq_zero.mp
  rw [← hdiff]
  apply OrderZero.pairing_zero j hj η hcont he _ hfE hiD
  apply OrderZero.continuous_pairing_zero (V := (R.zeroReductive hR).lieAlgebra) μ j η hd
  intro F hF heF x
  have htestF := htest _ (hF x).1 (hF x).2
  obtain ⟨T, -, htr, hI⟩ := hΘ.2.2 _ htestF
  have hiF := hΘ.2.1 _ htestF
  simp only [hext] at hiF htr
  have hcoeff (i : Fin n) : Integrable (fun g => F x g * c i g) μ :=
    ((hF x).1.continuous.mul (hcc i)).integrable_of_hasCompactSupport (hF x).2.mul_right
  unfold D
  rw [(pair_difference c hiF hcoeff).2, ← htr]
  exact sub_eq_zero.mpr (hcomp F (fun y => ⟨(hF y).1.continuous, (hF y).2⟩) heF x T
    (fun y => by simpa only [hext] using (hI y).2))

end Langlands.RealReductive
