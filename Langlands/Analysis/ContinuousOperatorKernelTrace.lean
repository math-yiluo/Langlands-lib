import Langlands.Analysis.KernelExpansionIntegrals
import Langlands.Analysis.ContinuousOperatorKernel

/-! # The diagonal trace of a continuous operator-valued kernel -/

noncomputable section

open Function MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Langlands.Analysis.OperatorIdeals

open KernelDiagonal

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (μ : Measure X) [IsProbabilityMeasure μ] (B : C(X × X, E →L[ℂ] E))

/-- The scalar matrix coefficient of an operator-valued kernel. -/
def continuousOperatorKernelEntry (a b : E) : C(X × X, ℂ) :=
  ⟨fun p => ⟪a, B p b⟫_ℂ,
    continuous_const.inner (B.continuous.clm_apply continuous_const)⟩

private def coefficientLp (a : E) : Lp E 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (innerSL ℂ a).compLpL 2 μ

private def inclusion (a : E) : ℂ →L[ℂ] E :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight a

private def inclusionLp (a : E) : Lp ℂ 2 μ →L[ℂ] Lp E 2 μ :=
  (inclusion a).compLpL 2 μ

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
  [CompleteSpace E] [IsProbabilityMeasure μ] in
private theorem inner_inclusionLp (a : E) (u : Lp E 2 μ) (v : Lp ℂ 2 μ) :
    ⟪u, inclusionLp μ a v⟫_ℂ = ⟪coefficientLp μ a u, v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(innerSL ℂ a).coeFn_compLpL u, (inclusion a).coeFn_compLpL v]
    with x hC hI
  change coefficientLp μ a u x = ⟪a, u x⟫_ℂ at hC
  change inclusionLp μ a v x = v x • a at hI
  rw [hC, hI, inner_smul_right, RCLike.inner_apply, inner_conj_symm]

variable [SecondCountableTopology X]

private theorem coefficientLp_comp_kernel_apply (a b : E) (v : Lp ℂ 2 μ) :
    (coefficientLp μ a (continuousOperatorKernel μ B (inclusionLp μ b v)) : X → ℂ) =ᵐ[μ]
      fun x => ∫ y, continuousOperatorKernelEntry B a b (x, y) * v y ∂μ := by
  let w := inclusionLp μ b v
  filter_upwards [(innerSL ℂ a).coeFn_compLpL (continuousOperatorKernel μ B w),
    continuousOperatorKernel_ae_apply μ B w] with x hx hK
  change coefficientLp μ a (continuousOperatorKernel μ B w) x =
    (innerSL ℂ a) (continuousOperatorKernel μ B w x) at hx
  change coefficientLp μ a (continuousOperatorKernel μ B w) x = _
  rw [hx, hK, ← (innerSL ℂ a).integral_comp_comm (integrable_continuousKernel_apply μ B w x)]
  apply integral_congr_ae
  filter_upwards [(inclusion b).coeFn_compLpL v] with y hy
  change w y = v y • b at hy
  rw [hy, map_smul, map_smul, smul_eq_mul, mul_comm]
  rfl

variable {s : Type*} (d : HilbertBasis s ℂ E)

private theorem integrable_sq_norm_Lp {Y V : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [NormedAddCommGroup V] (f : Lp V 2 ν) :
    Integrable (fun x => ‖f x‖ ^ 2) ν :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f)

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
  [CompleteSpace E] [IsProbabilityMeasure μ] [SecondCountableTopology X] in
private theorem summable_sq_norm_coefficientLp (z : Lp E 2 μ) :
    Summable (fun j => ‖coefficientLp μ (d j) z‖ ^ 2) ∧
      (∑' j, ‖coefficientLp μ (d j) z‖ ^ 2) ≤ ‖z‖ ^ 2 := by
  have hsum (t : Finset s) : ∑ j ∈ t, ‖coefficientLp μ (d j) z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    simp only [← integral_sq_norm_L2]
    have hC₂ (j : s) := integrable_sq_norm_Lp (coefficientLp μ (d j) z)
    rw [← integral_finsetSum t (fun j _ => hC₂ j)]
    apply integral_mono_ae (integrable_finsetSum t (fun j _ => hC₂ j)) (integrable_sq_norm_Lp z)
    have hC (j : s) : ∀ᵐ x ∂μ, coefficientLp μ (d j) z x = ⟪d j, z x⟫_ℂ :=
      (innerSL ℂ (d j)).coeFn_compLpL z
    have ht : ∀ᵐ x ∂μ, ∀ j ∈ t, coefficientLp μ (d j) z x = ⟪d j, z x⟫_ℂ :=
      (ae_ball_iff t.countable_toSet).mpr (fun j _ => hC j)
    filter_upwards [ht] with x hx
    have hParseval : HasSum (fun j => ‖⟪d j, z x⟫_ℂ‖ ^ 2) (‖z x‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, HilbertBasis.repr_apply_apply,
        LinearIsometryEquiv.norm_map] using (lp.hasSum_norm (p := 2) (by norm_num) (d.repr (z x)))
    rw [← hParseval.tsum_eq]
    rw [Finset.sum_congr rfl (fun j hj => congrArg (fun c : ℂ => ‖c‖ ^ 2) (hx j hj))]
    exact hParseval.summable.sum_le_tsum t (fun _ _ => sq_nonneg _)
  have h := summable_of_sum_le (fun j => sq_nonneg ‖coefficientLp μ (d j) z‖) hsum
  exact ⟨h, h.tsum_le_of_sum_le hsum⟩

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
  [CompleteSpace E] [IsProbabilityMeasure μ] [SecondCountableTopology X] in
private theorem summable_sq_norm_coefficientLp_family {ι : Type*} (z : ι → Lp E 2 μ)
    (hz : Summable (fun i => ‖z i‖ ^ 2)) :
    Summable fun p : ι × s => ‖coefficientLp μ (d p.2) (z p.1)‖ ^ 2 := by
  apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
  refine ⟨fun i => (summable_sq_norm_coefficientLp μ d (z i)).1, ?_⟩
  exact hz.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => sq_nonneg _)
    (fun i => (summable_sq_norm_coefficientLp μ d (z i)).2)

/-- A trace-class compact kernel operator with trace-class diagonal entries has
trace equal to the integral of the entry traces, for a countable coefficient basis. -/
theorem continuousOperatorKernel_trace (d : HilbertBasis s ℂ E) [Countable s]
    (hT : IsTraceClass (continuousOperatorKernel μ B))
    (hB : ∀ x, IsTraceClass (B (x, x))) :
    Integrable (fun x => operatorTrace (B (x, x))) μ ∧
      operatorTrace (continuousOperatorKernel μ B) = ∫ x, operatorTrace (B (x, x)) ∂μ := by
  let T := continuousOperatorKernel μ B
  obtain ⟨ι, hι, a, b, ha, hb, hTexp, htrace⟩ := exists_traceClass_expansion (Lp E 2 μ) T hT
  let _ : Countable ι := hι
  let α (p : ι × s) := coefficientLp μ (d p.2) (a p.1)
  let β (p : ι × s) := coefficientLp μ (d p.2) (b p.1)
  let g (p : ι × s) (x : X) := α p x * conj (β p x)
  let w (p : ι × s) (x : X) := energy (α p x) (β p x)
  have hw (p : ι × s) : Integrable (w p) μ :=
    ((integrable_sq_norm_Lp (α p)).add (integrable_sq_norm_Lp (β p))).div_const 2
  have hws : Summable (fun p => ∫ x, ‖w p x‖ ∂μ) := by
    have hE (p : ι × s) : (∫ x, ‖w p x‖ ∂μ) = (‖α p‖ ^ 2 + ‖β p‖ ^ 2) / 2 := by
      have hnon (x : X) : ‖w p x‖ = w p x := Real.norm_of_nonneg (energy_nonneg _ _)
      simp only [hnon]
      simp only [w, energy, integral_div,
        integral_add (integrable_sq_norm_Lp (α p)) (integrable_sq_norm_Lp (β p)), integral_sq_norm_L2]
    simp only [hE]
    exact ((summable_sq_norm_coefficientLp_family μ d a ha).add
      (summable_sq_norm_coefficientLp_family μ d b hb)).div_const 2
  have hg (p : ι × s) : Integrable (g p) μ := by
    change Integrable (fun x => inner ℂ (β p x) (α p x)) μ
    exact L2.integrable_inner (β p) (α p)
  have hgs : Summable (fun p => ∫ x, ‖g p x‖ ∂μ) := hws.of_nonneg_of_le
    (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun p => integral_mono (hg p).norm (hw p).norm fun _ =>
      (norm_mul_conj_le_energy _ _).trans (Real.le_norm_self _))
  have hentry (j : s) :
      ∀ᵐ x ∂μ, continuousOperatorKernelEntry B (d j) (d j) (x, x) = ∑' i, g (i, j) x := by
    let K := continuousOperatorKernelEntry B (d j) (d j)
    let S := (coefficientLp μ (d j)).comp (T.comp (inclusionLp μ (d j)))
    have hK : MemLp (fun p : X × X => K p) 2 (μ.prod μ) :=
      K.memLp (p := 2) (μ := μ.prod μ) ℂ
    have hS (v : Lp ℂ 2 μ) :
        HasSum (fun i => inner ℂ (β (i, j)) v • α (i, j)) (S v) := by
      simpa only [S, ContinuousLinearMap.comp_apply, map_smul, inner_inclusionLp, α, β] using
        (coefficientLp μ (d j)).hasSum (hTexp (inclusionLp μ (d j) v))
    refine ae_eq_diagonal_tsum (ν := μ) (K := fun x y => K (x, y))
      (fun i => Lp.memLp (α (i, j))) (fun i => Lp.memLp (β (i, j))) (hws.prod_symm.prod_factor j)
      (hK.integrable (by norm_num)) ?_ (Eventually.of_forall fun _ => K.continuous.continuousAt)
    intro A hA
    exact integral_square_eq_tsum_of_expansion hK (coefficientLp_comp_kernel_apply μ B (d j) (d j))
      hS hA (measure_ne_top μ A)
  have hα (p : ι × s) : ∀ᵐ x ∂μ, α p x = ⟪d p.2, a p.1 x⟫_ℂ :=
    (innerSL ℂ (d p.2)).coeFn_compLpL (a p.1)
  have hβ (p : ι × s) : ∀ᵐ x ∂μ, β p x = ⟪d p.2, b p.1 x⟫_ℂ :=
    (innerSL ℂ (d p.2)).coeFn_compLpL (b p.1)
  let q (i : ι) (x : X) := ⟪b i x, a i x⟫_ℂ
  have hdiag : (fun x => operatorTrace (B (x, x))) =ᵐ[μ] (fun x => ∑' i, q i x) := by
    filter_upwards [ae_all_iff.mpr hentry, ae_all_iff.mpr hα, ae_all_iff.mpr hβ,
      ae_summable_norm_of_summable_integral_norm hg hgs] with x hx hαx hβx hxabs
    have hxsum : Summable (fun p => g p x) := hxabs.of_norm
    have hq (i : ι) : (∑' j, g (i, j) x) = q i x := by
      change _ = ⟪b i x, a i x⟫_ℂ
      rw [← d.tsum_inner_mul_inner (b i x) (a i x)]
      apply tsum_congr
      intro j
      change α (i, j) x * conj (β (i, j) x) = _
      rw [hαx, hβx, inner_conj_symm (b i x) (d j), mul_comm]
    calc
      _ = ∑' j, continuousOperatorKernelEntry B (d j) (d j) (x, x) :=
        (operatorTraceBasis E (B (x, x)) s d (hB x)).2
      _ = ∑' j, ∑' i, g (i, j) x := tsum_congr hx
      _ = ∑' i, ∑' j, g (i, j) x := hxsum.tsum_comm
      _ = _ := tsum_congr hq
  have hq (i : ι) : Integrable (q i) μ := L2.integrable_inner (b i) (a i)
  have hqs : Summable (fun i => ∫ x, ‖q i x‖ ∂μ) := by
    apply ((ha.add hb).div_const 2).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _)
    intro i
    have ha₂ := integrable_sq_norm_Lp (a i)
    have hb₂ := integrable_sq_norm_Lp (b i)
    rw [← integral_sq_norm_L2 (a i), ← integral_sq_norm_L2 (b i),
      ← integral_add ha₂ hb₂, ← integral_div]
    refine integral_mono (hq i).norm ((ha₂.add hb₂).div_const 2) fun x => ?_
    exact (norm_inner_le_norm _ _).trans (by nlinarith [sq_nonneg (‖a i x‖ - ‖b i x‖)])
  refine ⟨(integrable_tsum_of_summable_integral_norm hq hqs).congr hdiag.symm, ?_⟩
  calc
    operatorTrace T = ∑' i, inner ℂ (b i) (a i) := htrace.tsum_eq.symm
    _ = ∫ x, (∑' i, q i x) ∂μ := by
      simpa only [L2.inner_def] using integral_tsum_of_summable_integral_norm hq hqs
    _ = _ := integral_congr_ae hdiag.symm

end Langlands.Analysis.OperatorIdeals
