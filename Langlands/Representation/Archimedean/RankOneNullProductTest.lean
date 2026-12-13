import Langlands.HarmonicAnalysis.Distribution.BilinFormLaplacianTest
import Langlands.Representation.Archimedean.RankOneNullOrbitDescent

/-! # Product tests for the positive null chart -/

set_option autoImplicit false

noncomputable section

open Set TopologicalSpace
open scoped ContDiff Distributions
open Langlands.Analysis Langlands.HarmonicAnalysis

namespace Langlands.Archimedean

variable {Z E : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Opens (Z × ℝ)} {Ω : Opens E} {l r : ℝ}

local notation "O" => Fin 2 → ℝ
local notation "V" => Fin 3 → ℝ
local notation "P" => (Z × ℝ) × O
local notation "Q" => (openIntervalBox 2 l r)
local notation "W" => productTestDomain U Q

/-- Real tests supported on the open interval used for one orbit variable. -/
def rankOneNullOrbitInterval (l r : ℝ) : Opens ℝ := ⟨Ioo l r, isOpen_Ioo⟩

local notation "I" => rankOneNullOrbitInterval l r

private theorem finTwoArrow_preimage_orbitInterval :
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) ⁻¹'
      (productTestDomain I I : Set (ℝ × ℝ)) = Q := by
  ext t
  change (t 0, t 1) ∈ productTestDomain I I ↔ t ∈ Q
  rw [mem_productTestDomain, mem_openIntervalBox]
  change (t 0 ∈ Ioo l r ∧ t 1 ∈ Ioo l r) ↔ _
  refine ⟨fun h i => ?_, fun h => ⟨h 0, h 1⟩⟩
  fin_cases i
  · exact h.1
  · exact h.2

/-- The orbit test with the two interval profiles in `u` and `y`. -/
def rankOneNullOrbitProductTest
    (η ζ : 𝓓(I, ℝ)) : 𝓓(Q, ℝ) :=
  openLinearTestPullbackCLM (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
    finTwoArrow_preimage_orbitInterval
    (productKernelTestCLM (TestFunction.postcompCLM (ContinuousLinearMap.mul ℝ ℝ) ζ) η)

theorem rankOneNullOrbitProductTest_apply (η ζ : 𝓓(I, ℝ)) (t : O) :
    rankOneNullOrbitProductTest η ζ t = η (t 0) * ζ (t 1) := by
  rw [rankOneNullOrbitProductTest, openLinearTestPullbackCLM_apply, productKernelTestCLM_apply]
  change ζ (t 1) * η (t 0) = _
  exact mul_comm _ _

variable (A : (Z × V) ≃L[ℝ] E)

local notation "e" => rankOneNullOrbitChart A Ω
local notation "K" => ContinuousLinearEquiv.trans (rankOneNullOrbitModel Z) A

/-- Push a product of the two orbit profiles and a radial test to the
ambient slice, with the density used for ordinary function pullback. -/
def rankOneNullProductTest (_hbox : W ≤ chartSource e)
    (η ζ : 𝓓(I, ℝ)) (φ : 𝓓(U, ℝ)) : 𝓓(Ω, ℝ) :=
  let ψ := rankOneNullOrbitProductTest η ζ
  let f := productKernelTestCLM (TestFunction.postcompCLM (ContinuousLinearMap.mul ℝ ℝ) ψ) φ
  chartTestToOpenCLM e (contDiff_rankOneNullOrbitChart_symm A Ω).contDiffOn
    (rankOneNullOrbitChart_target_subset A Ω) (TestFunction.monoCLM ℝ f)

theorem tsupport_rankOneNullProductTest_subset (hbox : W ≤ chartSource e)
    (η ζ : 𝓓(I, ℝ)) (φ : 𝓓(U, ℝ)) :
    tsupport (rankOneNullProductTest A hbox η ζ φ) ⊆ e '' (W : Set P) := by
  classical
  let ψ := rankOneNullOrbitProductTest η ζ
  let f := productKernelTestCLM (TestFunction.postcompCLM (ContinuousLinearMap.mul ℝ ℝ) ψ) φ
  change tsupport (chartTestToOpenCLM e (contDiff_rankOneNullOrbitChart_symm A Ω).contDiffOn
    (rankOneNullOrbitChart_target_subset A Ω) (TestFunction.monoCLM ℝ f)) ⊆ _
  rw [coe_chartTestToOpenCLM]
  exact (tsupport_chartTestToFullCLM_subset _ _ _).trans (image_mono (by
    rw [show ((TestFunction.monoCLM ℝ f : 𝓓(chartSource e, ℝ)) : P → ℝ) = f by simp [hbox]]
    exact f.tsupport_subset))

theorem rankOneNullProductTest_apply (hbox : W ≤ chartSource e)
    (η ζ : 𝓓(I, ℝ)) (φ : 𝓓(U, ℝ)) (x : E) :
    let z := A.symm x
    rankOneNullProductTest A hbox η ζ φ x =
      η (z.2 0) * ζ (z.2 2) * φ (z.1, rankOneNullQuadratic (z.2 0) (z.2 1) (z.2 2)) := by
  classical
  intro z
  let ψ := rankOneNullOrbitProductTest η ζ
  let f := productKernelTestCLM (TestFunction.postcompCLM (ContinuousLinearMap.mul ℝ ℝ) ψ) φ
  let p : P := ((z.1, rankOneNullQuadratic (z.2 0) (z.2 1) (z.2 2)), ![z.2 0, z.2 2])
  have hp : (e).symm x = p := rfl
  have hfp : f p = η (z.2 0) * ζ (z.2 2) * φ p.1 := by
    rw [productKernelTestCLM_apply]
    change ψ p.2 * φ p.1 = _
    rw [rankOneNullOrbitProductTest_apply]
    rfl
  change chartTestToOpenCLM e (contDiff_rankOneNullOrbitChart_symm A Ω).contDiffOn
    (rankOneNullOrbitChart_target_subset A Ω) (TestFunction.monoCLM ℝ f) x = _
  rw [congrFun (coe_chartTestToOpenCLM _ _ _ _)]
  by_cases hx : x ∈ (e).target
  · rw [chartTestToFullCLM_apply_of_mem _ _ _ hx, hp]
    simpa [hbox] using hfp
  · rw [chartTestToFullCLM_apply_of_notMem _ _ _ hx, ← hfp]
    by_contra hn
    have hP : p ∈ W := f.tsupport_subset (subset_tsupport _ (Ne.symm hn))
    have hS := hbox hP
    have hu := ((mem_rankOneNullOrbitChart_source A Ω p).mp hS).1
    have he : e p = x := by
      have hz : A z = x := A.apply_symm_apply x
      have hu' : z.2 0 ≠ 0 := hu.ne'
      rw [rankOneNullOrbitChart_apply, ← hz]
      apply congrArg (⇑A)
      refine Prod.ext rfl ?_
      funext i
      fin_cases i <;> simp [p, rankOneNullQuadratic, hu']
    exact hx (he ▸ (e).map_source hS)

/-- An ambient test supported in the image of the orbit box is the normalized
pushforward of its ordinary pullback multiplied by the chart Jacobian. -/
theorem exists_rankOneNullJacobianTest (hbox : W ≤ chartSource e)
    (f : 𝓓(Ω, ℝ)) (hf : tsupport f ⊆ e '' (W : Set P)) :
    ∃ g : 𝓓(W, ℝ),
      jacobianNormalizedOpenChartTestCLM (contDiffOn_rankOneNullOrbitChart A Ω)
        ((contDiff_rankOneNullOrbitChart_symm A Ω).contDiffOn) K hbox
        (rankOneNullOrbitChart_target_subset A Ω) g = f ∧
      ∀ p ∈ W, g p = f (e p) * (p.2 0)⁻¹ := by
  let he := contDiffOn_rankOneNullOrbitChart A Ω
  let hi : ContDiffOn ℝ ∞ (e).symm (e).target :=
    (contDiff_rankOneNullOrbitChart_symm A Ω).contDiffOn
  let ht := rankOneNullOrbitChart_target_subset A Ω
  have hft : tsupport f ⊆ (e).target := by
    rintro x hx
    obtain ⟨p, hp, rfl⟩ := hf hx
    exact (e).map_source (hbox hp)
  let f' : 𝓓(chartTarget e, ℝ) := ⟨f, f.contDiff, f.hasCompactSupport, hft⟩
  let g := pullbackChartTestCLM e he f'
  have hg : tsupport g ⊆ W := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := tsupport_pullbackChartTestCLM_subset e he f' hp
    obtain ⟨q, hq, rfl⟩ := hf hx
    rwa [(e).left_inv (hbox hq)]
  let g' : 𝓓(W, ℝ) := ⟨g, g.contDiff, g.hasCompactSupport, hg⟩
  let Jc := localScalarMultiplierCLM ((contDiffOn_chartAbsJacobian he hi K).mono hbox)
  refine ⟨Jc g', ?_, fun p hp => ?_⟩
  · have hinv : localScalarMultiplierCLM (contDiffOn_inv_chartAbsJacobian he hi K hbox)
        (Jc g') = g' := by
      ext p
      simp only [Jc, localScalarMultiplierCLM_apply]
      by_cases hp : p ∈ W
      · rw [mul_assoc, mul_inv_cancel₀ (chartAbsJacobian_pos he hi K (hbox hp)).ne', mul_one]
      · simp [g'.zero_on_compl hp]
    have hmono : (TestFunction.monoCLM ℝ g' : 𝓓(chartSource e, ℝ)) = g := by
      ext p
      change (TestFunction.monoCLM ℝ g' : 𝓓(chartSource e, ℝ)) p = g' p
      simp [hbox]
    change chartTestToOpenCLM e hi ht
      (TestFunction.monoCLM ℝ (localScalarMultiplierCLM
        (contDiffOn_inv_chartAbsJacobian he hi K hbox) (Jc g'))) = f
    rw [hinv, hmono]
    ext x
    rw [congrFun (coe_chartTestToOpenCLM e hi ht g)]
    by_cases hx : x ∈ (e).target
    · rw [chartTestToFullCLM_apply_of_mem e hi g hx]
      change pullbackChartTestCLM e he f' ((e).symm x) = _
      rw [pullbackChartTestCLM_apply_of_mem e he f' ((e).map_target hx), (e).right_inv hx]
      rfl
    · rw [chartTestToFullCLM_apply_of_notMem e hi g hx]
      exact (image_eq_zero_of_notMem_tsupport (fun hy => hx (hft hy))).symm
  · rw [show Jc g' p = g' p * chartAbsJacobian K e p from localScalarMultiplierCLM_apply _ _ _,
      rankOneNullOrbitChart_absJacobian A Ω ((mem_rankOneNullOrbitChart_source A Ω p).mp (hbox hp)).1]
    change pullbackChartTestCLM e he f' p * _ = _
    rw [pullbackChartTestCLM_apply_of_mem e he f' (hbox hp)]
    rfl

end Langlands.Archimedean
