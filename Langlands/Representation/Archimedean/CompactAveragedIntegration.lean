import Langlands.Representation.Archimedean.CompactSupportIntegratedAction
import Langlands.Representation.Unitary.CompactIsometricAverage
import Langlands.Analysis.HilbertSchmidtBasisProof
import Langlands.Analysis.OperatorIdeals
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section

open Function MeasureTheory Set Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported ENNReal Pointwise

set_option autoImplicit false

namespace Langlands.Archimedean

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem sum_sq_bound_of_adjoint (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H)
    {M : ℝ} (h : ∀ s : Finset ι, ∑ i ∈ s, ‖A.adjoint (b i)‖ ^ 2 ≤ M)
    (s : Finset ι) : ∑ i ∈ s, ‖A (b i)‖ ^ 2 ≤ M := by
  have hparseval (x : H) :
      HasSum (fun j => ‖inner ℂ (b j) x‖ ^ 2) (‖x‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, HilbertBasis.repr_apply_apply,
      LinearIsometryEquiv.norm_map] using
      (lp.hasSum_norm (p := 2) (by norm_num) (b.repr x))
  have hsum := hasSum_sum (s := s) (fun i _ => hparseval (A (b i)))
  rw [← hsum.tsum_eq]
  apply hsum.summable.tsum_le_of_sum_le
  intro t
  refine (Finset.sum_le_sum fun j _ => ?_).trans (h t)
  calc
    ∑ i ∈ s, ‖inner ℂ (b j) (A (b i))‖ ^ 2
      = ∑ i ∈ s, ‖inner ℂ (b i) (A.adjoint (b j))‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← A.adjoint_inner_left, norm_inner_symm]
    _ ≤ ‖A.adjoint (b j)‖ ^ 2 :=
      b.orthonormal.sum_inner_products_le _

private theorem sum_sq_comp_le (b : HilbertBasis ι ℂ H) (A D : H →L[ℂ] H)
    {M : ℝ} (h : ∀ s : Finset ι, ∑ i ∈ s, ‖A (b i)‖ ^ 2 ≤ M)
    (s : Finset ι) : ∑ i ∈ s, ‖A (D (b i))‖ ^ 2 ≤ ‖D‖ ^ 2 * M := by
  have hA (t : Finset ι) : ∑ i ∈ t, ‖A.adjoint (b i)‖ ^ 2 ≤ M :=
    sum_sq_bound_of_adjoint b A.adjoint (by simpa only [ContinuousLinearMap.adjoint_adjoint]) t
  refine sum_sq_bound_of_adjoint b (A.comp D) (fun t => ?_) s
  rw [ContinuousLinearMap.adjoint_comp]
  simp only [ContinuousLinearMap.comp_apply]
  calc
    ∑ i ∈ t, ‖D.adjoint (A.adjoint (b i))‖ ^ 2
      ≤ ∑ i ∈ t, ‖D‖ ^ 2 * ‖A.adjoint (b i)‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← mul_pow, ← ContinuousLinearMap.adjoint.norm_map D]
        exact pow_le_pow_left₀ (norm_nonneg _) (D.adjoint.le_opNorm _) _
    _ ≤ ‖D‖ ^ 2 * M := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hA t) (sq_nonneg _)

/-- Pull back a right translate of a weight to a compact space. -/
def compactRightTranslatedWeight {G K : Type*}
    [Mul G] [TopologicalSpace G] [ContinuousMul G] [TopologicalSpace K] [CompactSpace K]
    (j : K → G) (hj : Continuous j) (f : C_c(G, ℂ)) (g : G) : C_c(K, ℂ) :=
  ⟨⟨fun k => f (j k * g), f.continuous.comp (hj.mul continuous_const)⟩,
    HasCompactSupport.of_compactSpace _⟩

variable {G K : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  (σ : G →* (H →L[ℂ] H)) (hσ : IsContinuousRepresentation σ)
  (j : K →* G) (hj : Continuous j) (hσK : IsContinuousRepresentation (σ.comp j))
  (μ : Measure G) [μ.IsHaarMeasure] [SigmaFinite μ]

local notation "ν" => compactProbabilityHaar K

include hj in
/-- A uniform compact integration estimate along a continuous homomorphism
from a compact group implies that integration of continuous compactly
supported weights against the ambient action gives Hilbert–Schmidt operators. -/
theorem isHilbertSchmidt_integratedCompactSupportAction_of_compact_bound
    (b : HilbertBasis ι ℂ H) {C : ℝ} (hC : 0 ≤ C)
    (hcompact : ∀ (w : C_c(K, ℂ)) (s : Finset ι),
      ∑ i ∈ s, ‖integratedCompactSupportAction (σ.comp j) hσK ν w (b i)‖ ^ 2 ≤
        C * ∫ k, ‖w k‖ ^ 2 ∂ν)
    (f : C_c(G, ℂ)) : IsHilbertSchmidt (integratedCompactSupportAction σ hσ μ f) := by
  classical
  let T := integratedCompactSupportAction σ hσ μ f
  let S : Set G := range j * tsupport f
  have hS : IsCompact S := (isCompact_range hj).mul f.hasCompactSupport
  have hzero (g : G) (hg : g ∉ S) (k : K) : f (j k * g) = 0 := by
    by_contra hf
    apply hg
    exact ⟨j k⁻¹, ⟨k⁻¹, rfl⟩, j k * g, subset_tsupport f hf, by simp⟩
  obtain ⟨B, hB, hσB⟩ := exists_nonneg_opNorm_bound_on_compact σ hσ hS
  obtain ⟨L, hL⟩ := f.hasCompactSupport.isCompact_range f.continuous |>.exists_bound_of_continuousOn
    continuous_id.continuousOn
  have hfL (g : G) : ‖f g‖ ≤ L := hL _ ⟨g, rfl⟩
  let w := compactRightTranslatedWeight j hj f
  let A (g : G) := integratedCompactSupportAction (σ.comp j) hσK ν (w g)
  have hA (g : G) (s : Finset ι) : ∑ i ∈ s, ‖A g (b i)‖ ^ 2 ≤ C * L ^ 2 := by
    refine (hcompact (w g) s).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have hw : Integrable (fun k => ‖w g k‖ ^ 2) ν :=
      ((w g).continuous.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc
      ∫ k, ‖w g k‖ ^ 2 ∂ν ≤ ∫ _ : K, L ^ 2 ∂ν :=
        integral_mono_ae hw (integrable_const _) (ae_of_all _ fun k =>
          pow_le_pow_left₀ (norm_nonneg _) (hfL (j k * g)) _)
      _ = L ^ 2 := by simp
  have hsum (s : Finset ι) :
      ∑ i ∈ s, ‖T (b i)‖ ^ 2 ≤ (Real.sqrt (B ^ 2 * (C * L ^ 2)) * μ.real S) ^ 2 := by
    let Q (g : G) : PiLp 2 (fun _ : s => H) :=
      WithLp.toLp 2 (fun i => f g • σ g (b i))
    have hQ : Continuous Q := (PiLp.continuous_toLp 2 (fun _ : s => H)).comp
      (continuous_pi fun i =>
        f.continuous.smul (hσ.comp (continuous_id.prodMk
          (continuous_const : Continuous (fun _ : G => b i)))))
    have hQint : Integrable Q μ :=
      hQ.integrable_of_hasCompactSupport
        (HasCompactSupport.intro f.hasCompactSupport fun g hg => by
          ext i
          simp [Q, image_eq_zero_of_notMem_tsupport hg])
    let F (z : G × K) := Q (j z.2 * z.1)
    have hmul : Continuous (fun z : G × K => j z.2 * z.1) :=
      (hj.comp continuous_snd).mul continuous_fst
    have hF : Continuous F := hQ.comp hmul
    have hFzero (g : G) (hg : g ∉ S) (k : K) : F (g, k) = 0 := by
      ext i
      simp [F, Q, hzero g hg k]
    have hFint : Integrable F (μ.prod ν) :=
      hF.integrable_of_hasCompactSupport
        (HasCompactSupport.intro (hS.prod isCompact_univ) fun z hz =>
          hFzero z.1 (by simpa using hz) z.2)
    have hG (k : K) : Integrable (fun g => F (g, k)) μ := by
      exact (measurePreserving_mul_left μ (j k)).integrable_comp_of_integrable hQint
    have hK (g : G) : Integrable (fun k => F (g, k)) ν :=
      (hF.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    let v : PiLp 2 (fun _ : s => H) := WithLp.toLp 2 (fun i => T (b i))
    have hleft (k : K) : (∫ g, F (g, k) ∂μ) = v := by
      ext i
      let p := PiLp.proj (𝕜 := ℂ) 2 (fun _ : s => H) i
      change p (∫ g, F (g, k) ∂μ) = T (b i)
      rw [← p.integral_comp_comm (hG k)]
      exact integral_mul_left_eq_self (fun g => f g • σ g (b i)) (j k)
    have hright (g : G) :
        (∫ k, F (g, k) ∂ν) = WithLp.toLp 2 (fun i : s => A g (σ g (b i))) := by
      ext i
      let p := PiLp.proj (𝕜 := ℂ) 2 (fun _ : s => H) i
      change p (∫ k, F (g, k) ∂ν) = A g (σ g (b i))
      rw [← p.integral_comp_comm (hK g)]
      change (∫ k, f (j k * g) • σ (j k * g) (b i) ∂ν) =
        ∫ k, f (j k * g) • σ (j k) (σ g (b i)) ∂ν
      simp only [map_mul, mul_apply_eq_comp]
    have havg : v = ∫ g in S, (∫ k, F (g, k) ∂ν) ∂μ := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun g hg => by simp [hFzero g hg])]
      rw [integral_integral_swap hFint]
      simp [hleft]
    have hnorm (g : G) (hg : g ∈ S) :
        ‖∫ k, F (g, k) ∂ν‖ ≤ Real.sqrt (B ^ 2 * (C * L ^ 2)) := by
      apply (Real.le_sqrt (norm_nonneg _) (by positivity)).2
      rw [hright, PiLp.norm_sq_eq_of_L2]
      change (∑ i : s, ‖A g (σ g (b i))‖ ^ 2) ≤ _
      rw [Finset.sum_coe_sort s (fun i => ‖A g (σ g (b i))‖ ^ 2)]
      exact (sum_sq_comp_le b (A g) (σ g) (hA g) s).trans
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hσB g hg) _) (by positivity))
    have hv : ‖v‖ ≤ Real.sqrt (B ^ 2 * (C * L ^ 2)) * μ.real S := by
      rw [havg]
      exact norm_setIntegral_le_of_norm_le_const hS.measure_lt_top hnorm
    have hvSq := pow_le_pow_left₀ (norm_nonneg _) hv 2
    rw [← Finset.sum_coe_sort s (fun i => ‖T (b i)‖ ^ 2)]
    simpa only [v, PiLp.norm_sq_eq_of_L2, WithLp.ofLp_toLp] using hvSq
  have hb : Summable (fun i => ‖T (b i)‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) hsum
  obtain ⟨s, d, _⟩ := exists_hilbertBasis ℂ H
  exact ⟨s, d, ((hilbertSchmidtBasisIndependence H H ι s) T b d).1.mp hb⟩

end Langlands.Archimedean
