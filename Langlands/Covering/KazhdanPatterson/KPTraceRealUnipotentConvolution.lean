import Langlands.Covering.KazhdanPatterson.KPTraceRealTriangularHaar
import Langlands.Analysis.CompactlySupportedMulConvolution

/-! # Unipotent averages of convolution on real covers -/

noncomputable section
set_option maxHeartbeats 500000
namespace Langlands.KazhdanPatterson.RealTriangularLift
open Langlands.GeneralLinear Langlands.Hecke
open Langlands.Global.RankinSelbergGlobal.RealIwasawa
open MeasureTheory MeasureTheory.Measure
open scoped NNReal CompactlySupported

variable {m : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
  {L : Type*} [Group L]
local notation "A" => (Fin m → ℝ)
local notation "N" => (upperUnipotent m ℝ)
local notation "P" => ((A) × N)
variable (D : RealTriangularLift m G) [MeasurableSpace (upperUnipotent m ℝ)]
  (ν : Measure (upperUnipotent m ℝ))

/-- Unipotent integration after the lifted positive diagonal. -/
def average (F : G → ℂ) (t : A) : ℂ := ∫ u, F (D.lift (t,u)) ∂ν

private def kernel (j : L →* G) (F J : G → ℂ) (t : A) (u : N) (p : P × L) : ℂ :=
  F (D.chart j p) * J ((D.chart j p)⁻¹ * D.lift (t,u))

variable [BorelSpace (upperUnipotent m ℝ)] [ν.IsHaarMeasure]

private instance : SecondCountableTopology N :=
  (upperEntryCoordinates m (K := ℝ)).secondCountableTopology

private instance : LocallyCompactSpace N :=
  (upperEntryCoordinates m (K := ℝ)).isClosedEmbedding.locallyCompactSpace

private theorem kernel_integral (j : L →* G) (F J : G → ℂ) (t s : A) (v : N) (k : L) :
    (∫ u, D.kernel j F J t u ((s,v),k) ∂ν) =
      F (D.lift (s,v) * j k) * D.average ν (fun g => J (j k⁻¹ * g)) (t-s) := by
  simp only [kernel, chart, mul_inv_rev, mul_assoc, D.inv_mul_lift, integral_const_mul, map_inv]
  exact congrArg (F (D.lift (s,v) * j k) * ·) (integral_mul_left_eq_self (μ := ν)
    (fun u : N => J ((j k)⁻¹ * D.lift (t-s,u))) (conjTorus (-(t-s)) v)⁻¹)

variable [IsTopologicalGroup G]
  [TopologicalSpace L] [CompactSpace L] [T2Space L] [MeasurableSpace L] [BorelSpace L]
  {j : L →* G} (hj : Continuous j) (κ : Measure L) [IsFiniteMeasure κ]

include hj in
private theorem integrable_kernel (F J : C_c(G, ℂ)) (t : A) :
    Integrable (Function.uncurry (D.kernel j F J t)) (ν.prod ((volume.prod ν).prod κ)) := by
  let r := coordinates ∘ D.proj
  have hr : Continuous r := continuous_coordinates.comp D.continuous_proj
  let f := fun p : (G × G) × L => ((r (p.1.1 * p.1.2)).2, (r (p.1.1 * (j p.2)⁻¹),p.2))
  have hcf : Continuous f := by
    unfold f
    fun_prop
  have hc : Continuous (Function.uncurry (D.kernel j F J t)) := by
    have h₁ := D.continuous_chart hj
    have h₂ := D.continuous_lift
    unfold Function.uncurry kernel
    fun_prop
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (((F.hasCompactSupport.isCompact.prod J.hasCompactSupport.isCompact).prod isCompact_univ).image hcf)
  rintro ⟨u,x,k⟩ h
  let y := D.chart j (x,k)
  let z := y⁻¹ * D.lift (t,u)
  change F y * J z ≠ 0 at h
  refine ⟨((y,z),k), ⟨⟨subset_tsupport F (left_ne_zero_of_mul h),
    subset_tsupport J (right_ne_zero_of_mul h)⟩, Set.mem_univ _⟩, ?_⟩
  change ((r (y * (y⁻¹ * D.lift (t,u)))).2, (r (D.lift x * j k * (j k)⁻¹),k)) = _
  rw [mul_inv_cancel_left, mul_inv_cancel_right, show r (D.lift (t,u)) = (t,u) from
    D.coordinates_lift _, show r (D.lift x) = x from D.coordinates_lift _]

variable [SigmaFinite ν] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) {c : ℝ≥0} {H : Set G}
  (hμ : μ.restrict H = c • (((volume.prod ν).prod κ).map (D.chart j)))

include hj hμ in
theorem average_convolution (F J : C_c(G, ℂ)) (hF : ∀ g ∉ H, F g = 0) (t : A) :
    D.average ν (convolutionIntegral μ F J) t = (c : ℂ) *
      ∫ k, ∫ s, D.average ν (fun g => F (g * j k)) s *
        D.average ν (fun g => J (j k⁻¹ * g)) (t-s) ∂volume ∂κ := by
  have he (u : N) : convolutionIntegral μ F J (D.lift (t,u)) = (c : ℂ) *
      ∫ p, D.kernel j F J t u p ∂(volume.prod ν).prod κ := by
    have hc : Continuous (fun g => F g * J (g⁻¹ * D.lift (t,u))) := by fun_prop
    rw [convolutionIntegral, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := H) (fun g hg => by rw [hF g hg, zero_mul]), hμ, integral_smul_nnreal_measure,
      integral_map (D.continuous_chart hj).measurable.aemeasurable hc.aestronglyMeasurable,
      NNReal.smul_def, Complex.real_smul]
    rfl
  have hi := D.integrable_kernel ν hj κ F J t
  rw [average]
  simp_rw [he]
  rw [integral_const_mul, integral_integral_swap hi,
    integral_prod_symm (fun p : P × L => ∫ u, D.kernel j F J t u p ∂ν) hi.integral_prod_right]
  congr 1
  apply integral_congr_ae
  filter_upwards [hi.integral_prod_right.prod_left_ae] with k hk
  rw [integral_prod (fun x : P => ∫ u, D.kernel j F J t u (x,k) ∂ν) hk]
  simp only [kernel_integral, integral_mul_const, average]

include hj hμ in
theorem average_convolution_scalar (F J : C_c(G, ℂ)) (hF : ∀ g ∉ H, F g = 0)
    (τ : L → ℝ)
    (hf : ∀ k s, D.average ν (fun g => F (g * j k)) s = τ k • D.average ν F s)
    (hh : ∀ k s, D.average ν (fun g => J (j k * g)) s = τ k • D.average ν J s) (t : A) :
    D.average ν (convolutionIntegral μ F J) t =
      ((c : ℂ) * ((∫ k, τ k * τ k⁻¹ ∂κ : ℝ) : ℂ)) *
        ∫ s, D.average ν F s * D.average ν J (t-s) := by
  rw [D.average_convolution ν hj κ μ hμ F J hF t, mul_assoc, ← integral_complex_ofReal,
    ← integral_mul_const]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  dsimp only
  rw [hf, hh, Complex.real_smul, Complex.real_smul, Complex.ofReal_mul]
  ring

end Langlands.KazhdanPatterson.RealTriangularLift
