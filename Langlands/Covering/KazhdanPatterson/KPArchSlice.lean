import Langlands.Covering.KazhdanPatterson.KPArchWaveInversion
import Langlands.Covering.KazhdanPatterson.KPArchPlaceSwap

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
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

/-- The correlation kernel of a separated bump. -/
def splitCorr (α β : Bump) : Test := correlation μ ((factors P).bump α β).val

/-- Fix the complementary coordinate and extend the slice by a test on the complement. -/
def slice (u : G) (b f : Test) : Test :=
  let r : Test := by
    refine ⟨⟨fun x => f.val.val (x * q u), ?_⟩,
      f.property.comp_homeomorph (Homeomorph.mulRight (q u))⟩
    change ContMDiff 𝓘(ℝ, ArchimedeanMatrix K 2) 𝓘(ℝ, ℂ) ∞
      (fun x : A => f.val.val ((e).symm x * q u))
    have ha : ContMDiff 𝓘(ℝ, ArchimedeanMatrix K 2) 𝓘(ℝ, ArchimedeanMatrix K 2) ∞
        (fun x : A => x * e (q u)) := contMDiff_id.mul contMDiff_const
    simpa only [Function.comp_def, map_mul, ContinuousMulEquiv.symm_apply_apply] using
      f.val.property.comp ha
  (factors P).test r b

omit [MeasurableSpace G] [BorelSpace G] [μ.IsHaarMeasure] in
private theorem slice_val (u : G) (b f : Test) (g : G) :
    (slice P u b f).val.val g = f.val.val (p g * q u) * b.val.val (q g) := rfl

private theorem exchange (a b c d : G → ℂ)
    (h : ∀ x y, a (p x * q y) * b (p y * q x) = c x * d y) :
    (∫ g, a g ∂μ) * (∫ g, b g ∂μ) = (∫ g, c g ∂μ) * (∫ g, d g ∂μ) := by
  have : SFinite μ := sfinite_haar μ
  rw [← integral_prod_mul, ← integral_prod_mul]
  rw [← (measurePreserving_swap P μ).integral_comp
    (swapEquiv P).toHomeomorph.measurableEmbedding]
  exact integral_congr_ae (ae_of_all _ fun z => h z.1 z.2)

theorem splitCorr_exchange (α β γ : Bump) (x y : G) :
    (splitCorr P μ α β).val.val (p x * q y) * (splitCorr P μ γ β).val.val (p y * q x) =
      (splitCorr P μ α β).val.val x * (splitCorr P μ γ β).val.val y := by
  simp only [splitCorr, correlation_apply]
  apply exchange P μ
  intro a b
  simp only [KPArchFactors.bump, KPArchFactors.test, p_mul, q_mul, p_p, p_q, q_p, q_q,
    one_mul, mul_one, star_mul]
  ring

private theorem integral_star_pair {B : Type*} [Group B] [MeasurableSpace B] [MeasurableMul₂ B]
    (ν : Measure B) [ν.IsMulLeftInvariant] [SFinite ν] (f : B → ℂ) (hf : Integrable f ν)
    (hf' : Integrable (fun a => conj (f a)) ν) :
    (∫ g, ∫ a, conj (f a) * f (a * g) ∂ν ∂ν) = conj (∫ a, f a ∂ν) * ∫ a, f a ∂ν := by
  have hi : Integrable (Function.uncurry fun a g => conj (f a) * f (a * g)) (ν.prod ν) :=
    (measurePreserving_prod_mul ν ν).integrable_comp_of_integrable (hf'.mul_prod hf)
  rw [← integral_integral_swap hi]
  simp only [integral_const_mul, integral_mul_left_eq_self, integral_mul_const, integral_conj]

theorem integral_splitCorr_ne_zero (α β : Bump) :
    (∫ g, (splitCorr P μ α β).val.val g ∂μ) ≠ 0 := by
  have : SFinite μ := sfinite_haar μ
  let f := (factors P).bump α β
  have hn : (∫ a, f.val.val.val a ∂μ) ≠ 0 := by
    rw [show (∫ a, f.val.val.val a ∂μ) = (f.mass μ : ℂ) by
      rw [KPArchBump.mass, ← integral_complex_ofReal]
      exact integral_congr_ae (ae_of_all _ f.property.1)]
    exact Complex.ofReal_ne_zero.mpr (f.mass_pos μ).ne'
  simp only [splitCorr, correlation_apply]
  change (∫ g, ∫ a, conj (f.val.val.val a) * f.val.val.val (a * g) ∂μ ∂μ) ≠ 0
  rw [integral_star_pair μ f.val.val.val
    ((ArchimedeanGL.continuous K 2 f.val.val).integrable_of_hasCompactSupport f.val.property)
    ((continuous_star.comp (ArchimedeanGL.continuous K 2 f.val.val)).integrable_of_hasCompactSupport
      (f.val.property.comp_left (star_zero ℂ)))]
  exact mul_ne_zero (star_ne_zero.mpr hn) hn

variable [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]

omit [MeasurableSpace G] [BorelSpace G] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] in
private theorem spherical_first (s : ℝ) (g : G) : spherical P s g = spherical P s (p g) := by
  unfold spherical kpHeightSection
  apply integral_congr_ae
  filter_upwards with k
  rw [H_first]

/-- The ratio for a slice depends only on the common complementary bump. -/
def sliceRatio (β : Bump) (u : G) (b : Test) : ℂ :=
  (∫ g, (slice P u b (splitCorr P μ β β)).val.val g ∂μ) /
    ∫ g, (splitCorr P μ β β).val.val g ∂μ

omit [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] in
theorem sphericalTransform_slice (α β : Bump) (u : G) (b : Test) (s : ℝ) :
    sphericalTransform P μ (slice P u b (splitCorr P μ α β)) s =
      sphericalTransform P μ (splitCorr P μ α β) s * sliceRatio P μ β u b := by
  rw [sliceRatio, ← mul_div_assoc, eq_div_iff (integral_splitCorr_ne_zero P μ β β)]
  unfold sphericalTransform
  apply exchange P μ
  intro x y
  rw [slice_val, slice_val, spherical_first P s (p x * q y), spherical_first P s x]
  have he := splitCorr_exchange P μ α β β x (p y * q u)
  simp only [p_mul, q_mul, p_p, p_q, q_p, q_q, one_mul, mul_one] at he ⊢
  linear_combination b.val.val (q y) * spherical P s (p x) * he

theorem abel_slice_zero (α β : Bump) (u : G) (b : Test) :
    abel P μ (slice P u b (splitCorr P μ α β)) 0 =
      placeMass P μ (unitaryLaw P) ((factors P).bump α β).val * sliceRatio P μ β u b := by
  obtain ⟨hc, hf⟩ := abel_regular P μ (slice P u b (splitCorr P μ α β))
  have he : 𝓕 (abel P μ (slice P u b (splitCorr P μ α β))) = fun s =>
      sphericalTransform P μ (splitCorr P μ α β) s * sliceRatio P μ β u b :=
    (fourier_abel P μ _).trans (funext (sphericalTransform_slice P μ α β u b))
  have ht := integral_sphericalTransform_correlation P μ ((factors P).bump α β).val
  have hi : Integrable (𝓕 (abel P μ (slice P u b (splitCorr P μ α β)))) := by
    rw [he]
    exact ht.1.mul_const _
  rw [← (hc.integrable_of_hasCompactSupport hf).fourierInv_fourier_eq hi
    (hc.continuousAt (x := 0)), Real.fourierInv_eq', he]
  simpa [integral_mul_const, splitCorr] using congrArg (· * sliceRatio P μ β u b) ht.2

/-- The signed Abel value vanishes for every fixed complementary coordinate,
with an arbitrary extension test on the complementary group. -/
theorem abel_slice_cancel (s : KPSplitPair K)
    (h : let t := s.tests K (factors P)
         placeMass P μ (unitaryLaw P) t.1 + s.coeff * placeMass P μ (unitaryLaw P) t.2 = 0)
    (u : G) (b : Test) :
    abel P μ (slice P u b (splitCorr P μ s.first s.common)) 0 +
      s.coeff * abel P μ (slice P u b (splitCorr P μ s.second s.common)) 0 = 0 := by
  rw [abel_slice_zero, abel_slice_zero, ← mul_assoc s.coeff, ← add_mul]
  exact mul_eq_zero_of_left h _

end Langlands.KazhdanPatterson.KPArchRadial
