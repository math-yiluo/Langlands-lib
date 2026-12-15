import Langlands.Covering.KazhdanPatterson.KPArchOrbitDensity
import Langlands.Covering.KazhdanPatterson.KPArchSlice

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Function
open scoped Classical Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.KazhdanPatterson.KPArchRadial

open Langlands.Global Langlands.Global.ArchimedeanGL
open Langlands.TraceFormula.ArchimedeanUnitary
open scoped FourierTransform ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
  (P : ArchimedeanPlaceModel K 𝕜)
local notation "G" => InfiniteAdelicGL K 2
local notation "A" => ArchimedeanGL K 2
local notation "e" => archimedeanGLCoordinates K 2
local notation "p" => KPArchFactors.p (factors P)
local notation "q" => KPArchFactors.q (factors P)
variable [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
  (μ : Measure (InfiniteAdelicGL K 2)) [μ.IsHaarMeasure]

private local instance : SecondCountableTopology G := infiniteGL_secondCountableTopology K 2

private local instance : LocallyCompactSpace G := by
  let : LocallyCompactSpace (ArchimedeanMatrix K 2) := inferInstanceAs
    (LocallyCompactSpace (Fin 2 → Fin 2 → NumberField.mixedEmbedding.mixedSpace K))
  let : LocallyCompactSpace A := (Units.isOpenEmbedding_val (R := ArchimedeanMatrix K 2)).locallyCompactSpace
  exact (e).toHomeomorph.isOpenEmbedding.locallyCompactSpace

private theorem sfinite_haar {B : Type*} [Group B] [TopologicalSpace B]
    [LocallyCompactSpace B] [SecondCountableTopology B] [MeasurableSpace B]
    (ν : Measure B) [ν.IsHaarMeasure] : SFinite ν := by infer_instance

local notation "Test" => SmoothCompactKernel K 2
local notation "Bump" => KPArchBump K 2

/-- Square of a nonnegative test used for the complementary coordinate. -/
def squareBump (b : Bump) : Bump := by
  let r : Test := by
    refine ⟨⟨fun g => b.val.val.val g * b.val.val.val g, ?_⟩, b.val.property.mul_right⟩
    intro x
    exact contDiff_mul.contDiffAt.comp_contMDiffAt
      ((b.val.val.property.prodMk_space b.val.val.property) x)
  refine ⟨r, fun g => ?_, mul_ne_zero b.property.2 b.property.2⟩
  exact (congrArg₂ (· * ·) (b.property.1 g) (b.property.1 g)).trans
    (by simp only [r, norm_mul, Complex.ofReal_mul])

private theorem exists_reference (b : Bump) :
    ∃ w : G → ℂ, Continuous (fun g => w (p g) * b.val.val.val (q g)) ∧
      HasCompactSupport (fun g => w (p g) * b.val.val.val (q g)) ∧
      kpHeightDensity μ (H P) (diagonal P)
        (fun g => w (p g) * b.val.val.val (q g) * b.val.val.val (q g)) 0 ≠ 0 := by
  have : SFinite μ := sfinite_haar μ
  let r := (factors P).bump b (squareBump b)
  have hn : (∫ g, r.val.val.val g ∂μ) ≠ 0 := by
    rw [show (∫ g, r.val.val.val g ∂μ) = (r.mass μ : ℂ) by
      rw [KPArchBump.mass, ← integral_complex_ofReal]
      exact integral_congr_ae (ae_of_all _ r.property.1)]
    exact Complex.ofReal_ne_zero.mpr (r.mass_pos μ).ne'
  have hc := ArchimedeanGL.continuous K 2 r.val.val
  have he := integral_kpHeightDensity_mul μ (H P) (diagonal P) (continuous_H P)
    (continuous_diagonal P) (H_diagonal P) hc r.val.property (continuous_const (y := (1 : ℂ)))
  simp only [mul_one] at he
  have hx : ∃ t, kpHeightDensity μ (H P) (diagonal P) r.val.val.val t ≠ 0 := by
    by_contra! h
    simp only [h, integral_zero] at he
    exact hn he.symm
  obtain ⟨t, ht⟩ := hx
  let j := (factors P).bump b b
  let w : G → ℂ := fun g => b.val.val.val (axis P t * g)
  have hj : (fun g => w (p g) * b.val.val.val (q g)) = fun g => j.val.val.val (axis P t * g) := by
    funext g
    change _ = b.val.val.val (p (axis P t * g)) * b.val.val.val (q (axis P t * g))
    simp only [p_mul, q_mul, axis, p_p, q_p, one_mul, w]
  refine ⟨w, hj.symm ▸ ?_, hj.symm ▸ ?_, ?_⟩
  · exact (ArchimedeanGL.continuous K 2 j.val.val).comp (continuous_const.mul continuous_id)
  · exact j.val.property.comp_homeomorph (Homeomorph.mulLeft (axis P t))
  have hr : (fun g => w (p g) * b.val.val.val (q g) * b.val.val.val (q g)) =
      fun g => r.val.val.val (axis P t * g) := by
    funext g
    change _ = b.val.val.val (p (axis P t * g)) *
      (b.val.val.val (q (axis P t * g)) * b.val.val.val (q (axis P t * g)))
    simp only [w, p_mul, q_mul, axis, p_p, q_p, one_mul, mul_assoc]
  rw [hr, kpHeightDensity_shift μ (H P) (diagonal P) (continuous_H P)
    (continuous_diagonal P) (H_diagonal P) hc r.val.property (axis P t) t (H_axis P t)]
  simpa only [add_zero] using ht

local notation "U" => Matrix.unitaryGroup (Fin 2) 𝕜
variable [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]

private theorem first_countable (B : Type*) [TopologicalSpace B] [SecondCountableTopology B] :
    FirstCountableTopology B := inferInstance

private theorem regular_space (B : Type*) [TopologicalSpace B] [T2Space B] :
    R1Space B := inferInstance

omit [MeasurableSpace G] [BorelSpace G] in
theorem leftAverage_continuous_compact (f : Test) :
    Continuous (leftAverage P f) ∧ HasCompactSupport (leftAverage P f) := by
  have : FirstCountableTopology G := first_countable G
  have : R1Space G := regular_space G
  have hk := continuous_compact P
  constructor
  · have hh : Continuous (uncurry fun (g : G) (k : U) => f.val.val ((compact P k)⁻¹ * g)) :=
      (ArchimedeanGL.continuous K 2 f.val).comp ((hk.comp continuous_snd).inv.mul continuous_fst)
    unfold leftAverage
    simpa only [setIntegral_univ] using
      (continuous_parametric_integral_of_continuous (μ := unitaryLaw P) hh isCompact_univ)
  · apply HasCompactSupport.of_support_subset_isCompact ((isCompact_range hk).mul f.property.isCompact)
    intro g hg
    by_contra hn
    apply hg
    refine (integral_congr_ae (ae_of_all _ ?_)).trans (integral_zero U ℂ)
    intro k
    by_contra h
    exact hn ⟨_, mem_range_self k, _, subset_tsupport _ h, mul_inv_cancel_left _ _⟩

omit [MeasurableSpace G] [BorelSpace G] [BorelSpace U] in
theorem leftAverage_slice (u : G) (b f : Test) (g : G) :
    leftAverage P (slice P u b f) g = leftAverage P f (p g * q u) * b.val.val (q g) := by
  unfold leftAverage
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with k
  have hq : q (compact P k⁻¹) = 1 := by rw [← p_compact P k⁻¹, q_p]
  change f.val.val (p ((compact P k)⁻¹ * g) * q u) * b.val.val (q ((compact P k)⁻¹ * g)) = _
  rw [← compact_inv, p_mul, p_compact, q_mul, hq, one_mul, mul_assoc]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  (ν : Measure 𝕜) [ν.IsAddHaarMeasure] (ρ : Measure (Matrix.unitaryGroup (Fin 2) 𝕜)) [ρ.IsHaarMeasure]

/-- The averaged integral of a test over the height-zero orbit, at complementary argument `u`. -/
def singular (f : Test) (u : G) : ℂ :=
  orbital P ν ρ (fun y => leftAverage P f (y * q u)) 0

private theorem exists_scale (b : Bump) : ∃ c d : ℂ, c ≠ 0 ∧ ∀ (f : Test) (u : G),
    abel P μ (slice P u (squareBump b).val f) 0 * d = c * singular P ν ρ f u := by
  obtain ⟨w, hw, hj, hn⟩ := exists_reference P μ b
  refine ⟨_, orbital P ν ρ w 0, hn, ?_⟩
  intro f u
  have hv := leftAverage_continuous_compact P (slice P u b.val f)
  rw [funext (leftAverage_slice P u b.val f)] at hv
  have he := orbital_density P μ ν ρ (v := fun y => leftAverage P f (y * q u))
    (b := b.val.val.val) (w := w) hv.1 hv.2 hw hj (ArchimedeanGL.continuous K 2 b.val.val)
    b.property.2 0
  simp only [abel, zero_div, Real.exp_zero, Complex.ofReal_one, mul_one,
    funext (leftAverage_slice P u (squareBump b).val f)]
  simp only [mul_assoc] at he ⊢
  exact he

theorem singular_cancel (s : KPSplitPair K)
    (h : let t := s.tests K (factors P)
         placeMass P μ (unitaryLaw P) t.1 + s.coeff * placeMass P μ (unitaryLaw P) t.2 = 0)
    (u : G) :
    singular P ν ρ (splitCorr P μ s.first s.common) u +
      s.coeff * singular P ν ρ (splitCorr P μ s.second s.common) u = 0 := by
  obtain ⟨c, d, hc, he⟩ := exists_scale P μ ν ρ s.common
  apply mul_left_cancel₀ hc
  rw [mul_zero, mul_add, mul_left_comm c s.coeff, ← he, ← he, ← mul_assoc s.coeff, ← add_mul,
    abel_slice_cancel P μ s h, zero_mul]

end Langlands.KazhdanPatterson.KPArchRadial
