import Langlands.Covering.KazhdanPatterson.KPLinearSpectralMass

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Function
open scoped Classical Topology Manifold ContDiff Matrix.Norms.Operator Pointwise

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.ArchimedeanGL

variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
local notation "G" => InfiniteAdelicGL K n
local notation "M" => Langlands.Global.ArchimedeanMatrix K n
local notation "G'" => Langlands.Global.ArchimedeanGL K n
local notation "e" => archimedeanGLCoordinates K n
local notation "Test" => SmoothCompactKernel K n

/-- Two smooth factors of an archimedean group element, both preserving the identity. -/
structure KPArchFactors where
  p : G → G
  q : G → G
  p_one : p 1 = 1
  q_one : q 1 = 1
  mul_eq : ∀ g, p g * q g = g
  smooth_p : ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, M) ∞ (fun x : G' => e (p ((e).symm x)))
  smooth_q : ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, M) ∞ (fun x : G' => e (q ((e).symm x)))

/-- Nonnegative tests nonvanishing at the identity. -/
def KPArchBump := {φ : Test // (∀ g, φ.val.val g = (‖φ.val.val g‖ : ℂ)) ∧ φ.val.val 1 ≠ 0}

variable {K n}

private local instance modelLocallyCompactSpace : LocallyCompactSpace G' :=
  letI : LocallyCompactSpace M := inferInstanceAs
    (LocallyCompactSpace (Fin n → Fin n → NumberField.mixedEmbedding.mixedSpace K))
  (Units.isOpenEmbedding_val (R := M)).locallyCompactSpace

private local instance modelSecondCountableTopology : SecondCountableTopology G' :=
  letI : SecondCountableTopology M := inferInstanceAs
    (SecondCountableTopology (Fin n → Fin n → NumberField.mixedEmbedding.mixedSpace K))
  (Units.isOpenEmbedding_val (R := M)).isEmbedding.secondCountableTopology

/-- A nonnegative smooth test may be concentrated in any identity neighborhood. -/
theorem exists_kpArchBump {U : Set (InfiniteAdelicGL K n)} (hU : U ∈ 𝓝 1) :
    ∃ φ : KPArchBump K n, support φ.val.val.val ⊆ U := by
  have hu : (e).symm ⁻¹' U ∈ 𝓝 (1 : G') :=
    (e).symm.continuous.continuousAt.preimage_mem_nhds (by change U ∈ 𝓝 ((e).symm 1); rwa [map_one])
  obtain ⟨V, hV, ho, h1⟩ := mem_nhds_iff.mp hu
  obtain ⟨S, hS, h1S, hSV⟩ := exists_compact_subset ho h1
  obtain ⟨f, hsf, hdf, hpos⟩ := isOpen_interior.exists_contMDiff_support_eq
    (n := (⊤ : ℕ∞)) (𝓘(ℝ, M)) (s := interior S)
  have hf : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact hS
    (hsf ▸ interior_subset)
  let φ : G → ℂ := fun g => f (e g)
  have hd : φ ∈ smoothFunctions K n := by
    change ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℂ) ∞ (fun g : G' => φ ((e).symm g))
    simp only [φ, ContinuousMulEquiv.apply_symm_apply]
    exact Complex.ofRealCLM.contDiff.contMDiff.comp hdf
  have hc : HasCompactSupport φ := (hf.comp_homeomorph (e).toHomeomorph).comp_left
    (g := Complex.ofReal) (by simp)
  refine ⟨⟨⟨⟨φ, hd⟩, hc⟩, fun g => ?_, ?_⟩, ?_⟩
  · simp only [φ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hpos _)]
  · rw [← hsf] at h1S
    change φ 1 ≠ 0
    simpa only [φ, map_one, Complex.ofReal_ne_zero] using (show f 1 ≠ 0 from h1S)
  · intro g hg
    have h : e g ∈ support f := fun he => hg (by change φ g = 0; simp [φ, he])
    rw [hsf] at h
    have hu' : (e).symm (e g) ∈ U := hV (hSV (interior_subset h))
    rwa [ContinuousMulEquiv.symm_apply_apply] at hu'

namespace KPArchFactors


/-- A product of tests on the two smooth factors. -/
def test (D : KPArchFactors K n) (φ ψ : Test) : Test := by
  let F : G → ℂ := fun g => φ.val.val (D.p g) * ψ.val.val (D.q g)
  have hd : F ∈ smoothFunctions K n := by
    have h := (φ.val.property.comp D.smooth_p).prodMk_space (ψ.val.property.comp D.smooth_q)
    simp only [comp_def, ContinuousMulEquiv.symm_apply_apply] at h
    intro x
    exact contDiff_mul.contDiffAt.comp_contMDiffAt (h x)
  have hs := φ.property.isCompact.mul ψ.property.isCompact
  refine ⟨⟨F, hd⟩, hs.of_isClosed_subset isClosed_closure (closure_minimal ?_ hs.isClosed)⟩
  intro g hg
  change φ.val.val (D.p g) * ψ.val.val (D.q g) ≠ 0 at hg
  exact ⟨_, subset_tsupport _ (left_ne_zero_of_mul hg), _, subset_tsupport _ (right_ne_zero_of_mul hg),
    D.mul_eq g⟩

/-- Restricting the two bumps to complementary factors keeps the product nonzero at one. -/
def bump (D : KPArchFactors K n) (φ ψ : KPArchBump K n) : KPArchBump K n := by
  refine ⟨D.test φ.val ψ.val, fun g => ?_, ?_⟩
  · change φ.val.val.val (D.p g) * ψ.val.val.val (D.q g) = _
    exact (congrArg₂ (· * ·) (φ.property.1 (D.p g)) (ψ.property.1 (D.q g))).trans
      (by simp only [test, norm_mul, Complex.ofReal_mul])
  · change φ.val.val.val (D.p 1) * ψ.val.val.val (D.q 1) ≠ 0
    rw [D.p_one, D.q_one]
    exact mul_ne_zero φ.property.2 ψ.property.2

end KPArchFactors
end Langlands.KazhdanPatterson
