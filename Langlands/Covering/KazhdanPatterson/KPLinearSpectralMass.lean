import Langlands.Covering.KazhdanPatterson.KPLinearSignedTrace

noncomputable section

open MeasureTheory Set
open scoped Classical Topology Manifold ContDiff Matrix.Norms.Operator InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson
universe uF

open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.Archimedean

variable {F : Type uF} [Field F] [NumberField F] {n : ℕ}

local notation "M" => Langlands.Global.ArchimedeanMatrix F n
local notation "G'" => Langlands.Global.ArchimedeanGL F n
local notation "coords" => archimedeanGLCoordinates F n
local notation "Test" => SmoothCompactKernel F n

private local instance modelCompleteSpace : CompleteSpace M :=
  inferInstanceAs (CompleteSpace (Fin n → Fin n → NumberField.mixedEmbedding.mixedSpace F))
private def pullWeight (f : smoothCompactKernels M G') : Test :=
  ⟨⟨f.val ∘ coords, by
    change ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℂ) ∞ (fun g : G' => f.val (coords ((coords).symm g)))
    simpa only [ContinuousMulEquiv.apply_symm_apply] using f.property.1⟩,
    f.property.2.comp_homeomorph (coords).toHomeomorph⟩
variable [MeasurableSpace (InfiniteAdelicGL F n)] [BorelSpace (InfiniteAdelicGL F n)]
variable (μ : Measure (InfiniteAdelicGL F n)) [μ.IsHaarMeasure]

private local instance modelMeasurableSpace : MeasurableSpace G' := borel _
private local instance modelBorelSpace : BorelSpace G' := ⟨rfl⟩

private local instance modelLocallyCompactSpace : LocallyCompactSpace G' :=
  letI : LocallyCompactSpace M := inferInstanceAs
    (LocallyCompactSpace (Fin n → Fin n → NumberField.mixedEmbedding.mixedSpace F))
  (Units.isOpenEmbedding_val (R := M)).locallyCompactSpace

private local instance modelSecondCountableTopology : SecondCountableTopology G' :=
  letI : SecondCountableTopology M := inferInstanceAs
    (SecondCountableTopology (Fin n → Fin n → NumberField.mixedEmbedding.mixedSpace F))
  (Units.isOpenEmbedding_val (R := M)).isEmbedding.secondCountableTopology

variable {X : Type*} [TopologicalSpace X] (b : X → InfiniteAdelicGL F n → ℂ)

/-- The transform of a smooth compact test against a family of coefficient functions. -/
def kpArchTransform (φ : Test) (x : X) : ℂ := ∫ g, φ.val.val g * b x g ∂μ

/-- A single mass-one smooth test can approximate the value at the identity
uniformly over a compact parameter set. -/
theorem exists_kpArchTransform_close (hb : Continuous (Function.uncurry b))
    (h1 : ∀ x, b x 1 = 1) (s : Set X) (hs : IsCompact s) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Test, (∫ g, ‖φ.val.val g‖ ∂μ) = 1 ∧ ∀ x ∈ s, ‖kpArchTransform μ b φ x - 1‖ ≤ ε := by
  let ν : Measure G' := μ.map coords
  let : ν.IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map μ coords
  let W := {p : X × G' | ‖b p.1 ((coords).symm p.2) - 1‖ < ε}
  have ho : IsOpen W := isOpen_lt ((hb.comp (continuous_fst.prodMk
    ((coords).symm.continuous.comp continuous_snd))).sub continuous_const).norm continuous_const
  have hw : s ×ˢ ({1} : Set G') ⊆ W := by
    rintro ⟨x, y⟩ ⟨_, hy⟩
    change y = 1 at hy
    change ‖b x ((coords).symm y) - 1‖ < ε
    simpa only [hy, map_one, h1, sub_self, norm_zero] using hε
  obtain ⟨V, U, -, hU, hV, hU1, hVU⟩ := generalized_tube_lemma hs isCompact_singleton ho hw
  obtain ⟨φ, hsφ, hcomp, hsub, hmass, habs⟩ := exists_normalizedSmoothWeight (A := M) ν U
    (hU.mem_nhds (hU1 (mem_singleton _)))
  let f : Test := pullWeight ⟨φ, hsφ, hcomp⟩
  have hm : (∫ g, f.val.val g ∂μ) = 1 := by
    rw [← hmass]
    exact (integral_map_equiv (coords).toHomeomorph.toMeasurableEquiv φ).symm
  have hn : (∫ g, ‖f.val.val g‖ ∂μ) = 1 := by
    rw [← habs]
    exact (integral_map_equiv (coords).toHomeomorph.toMeasurableEquiv (fun g => ‖φ g‖)).symm
  refine ⟨f, hn, fun x hx => ?_⟩
  have hc := ArchimedeanGL.continuous F n f.val
  have hbx : Continuous (b x) := hb.comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (fun g => f.val.val g * b x g) μ :=
    (hc.mul hbx).integrable_of_hasCompactSupport (HasCompactSupport.mul_right f.property)
  refine Analysis.NormalizedAverage.norm_integral_smul_sub_le f.val.val (b x) (1 : ℂ) hi
    (hc.integrable_of_hasCompactSupport f.property) hm hn (fun g hg => ?_)
  have hp : (x, coords g) ∈ W := hVU ⟨hV hx, hsub (subset_tsupport φ (Function.mem_support.mpr hg))⟩
  change ‖b x ((coords).symm (coords g)) - 1‖ < ε at hp
  rw [ContinuousMulEquiv.symm_apply_apply] at hp
  exact hp.le

variable [MeasurableSpace X] (ρ : Measure X)

/-- Total squared magnitude of the transformed test. -/
def kpArchSpectralMass (φ : Test) : ℂ := ((∫ x, ‖kpArchTransform μ b φ x‖ ^ 2 ∂ρ : ℝ) : ℂ)

/-- Infinite spectral mass on the parameter space forces the ratio to the squared
L¹ norm to be unbounded, provided each smooth transform is square integrable. -/
theorem kpArchSpectralMass_unbounded [T2Space X] [BorelSpace X] [IsLocallyFiniteMeasure ρ]
    (hb : Continuous (Function.uncurry b)) (h1 : ∀ x, b x 1 = 1)
    (hρ : ∀ B : ℝ, 0 < B → ∃ s : Set X, IsCompact s ∧ B < ρ.real s)
    (hi : ∀ φ : Test, Integrable (fun x => ‖kpArchTransform μ b φ x‖ ^ 2) ρ) (R : ℝ) (hR : 0 < R) :
    ∃ φ : Test, R * (∫ g, ‖φ.val.val g‖ ∂μ) ^ 2 < ‖kpArchSpectralMass μ b ρ φ‖ := by
  obtain ⟨s, hs, hmass⟩ := hρ (4 * R) (by positivity)
  obtain ⟨φ, hn, hφ⟩ := exists_kpArchTransform_close μ b hb h1 s hs (ε := 1/2) (by norm_num)
  have hl (x : X) (hx : x ∈ s) : 1/4 ≤ ‖kpArchTransform μ b φ x‖ ^ 2 := by
    have ht := norm_sub_norm_le (1 : ℂ) (kpArchTransform μ b φ x)
    rw [norm_one, norm_sub_rev] at ht
    nlinarith [hφ x hx]
  refine ⟨φ, ?_⟩
  rw [hn, one_pow, mul_one, kpArchSpectralMass, Complex.norm_real, Real.norm_eq_abs]
  calc
    R < ρ.real s * (1/4) := by linarith
    _ = ∫ _ in s, (1/4 : ℝ) ∂ρ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in s, ‖kpArchTransform μ b φ x‖ ^ 2 ∂ρ :=
      setIntegral_mono_on (integrableOn_const hs.measure_lt_top.ne) (hi φ).integrableOn hs.measurableSet hl
    _ ≤ ∫ x, ‖kpArchTransform μ b φ x‖ ^ 2 ∂ρ := setIntegral_le_integral (hi φ) (ae_of_all _ fun _ => sq_nonneg _)
    _ ≤ _ := le_abs_self _

end Langlands.KazhdanPatterson
