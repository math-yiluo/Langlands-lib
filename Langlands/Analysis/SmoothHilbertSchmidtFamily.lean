import Langlands.Analysis.ContinuousOperatorKernelHilbertSchmidt
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Uniform Hilbert–Schmidt estimates from individual smooth tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open scoped ContDiff lp Topology
open Filter

namespace Langlands.Analysis.OperatorIdeals

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A continuous linear family on a Banach space which is everywhere
Hilbert–Schmidt is continuous in the Hilbert–Schmidt norm. -/
theorem hilbertSchmidt_adjoint_uniform {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [CompleteSpace D] (A : D →L[ℂ] H →L[ℂ] H) (ha : ∀ x, IsHilbertSchmidt (A x))
    {ι : Type*} (b : HilbertBasis ι ℂ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∀ s : Finset ι,
      ∑ j ∈ s, ‖(A x).adjoint (b j)‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
  have hs (x : D) : Summable fun j => ‖A x (b j)‖ ^ 2 := by
    obtain ⟨τ,d,hd⟩ := ha x
    exact (hilbertSchmidtBasisIndependence _ _ _ _ (A x) d b).1.mp hd
  let L : D →ₗ[ℂ] ℓ²(ι, H) := {
    toFun := fun x => ⟨fun j => A x (b j), memℓp_gen (by simpa using hs x)⟩
    map_add' := fun x y => lp.ext (funext fun j => by
      change A (x+y) (b j) = A x (b j) + A y (b j)
      rw [map_add,add_apply])
    map_smul' := fun a x => lp.ext (funext fun j => by
      change A (a • x) (b j) = a • A x (b j)
      rw [map_smul,smul_apply]) }
  have hL : Continuous L := by
    refine L.continuous_of_seq_closed_graph fun u x y hu hy => lp.ext (funext fun j => ?_)
    have hc : Continuous fun z : ℓ²(ι,H) => z j :=
      (continuous_apply j).comp lp.uniformContinuous_coe.continuous
    exact tendsto_nhds_unique ((hc.tendsto _).comp hy)
      (((A.continuous.clm_apply (continuous_const (y := b j))).tendsto x).comp hu)
  let P : D →L[ℂ] ℓ²(ι,H) := ⟨L,hL⟩
  refine ⟨‖P‖, norm_nonneg P, fun x s => ?_⟩
  have h : ‖P x‖ ^ 2 = ∑' j, ‖A x (b j)‖ ^ 2 := by
    change ‖P x‖ ^ 2 = ∑' j, ‖(P x) j‖ ^ 2
    simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (P x)
  have hd := isHilbertSchmidt_adjoint _ (ha x)
  have htr := hilbertSchmidtProductTrace _ _ _ _ (A x) (A x).adjoint b b (ha x) hd
  obtain ⟨τ,d,hd⟩ := hd
  have hsum := (hilbertSchmidtBasisIndependence _ _ _ _ (A x).adjoint d b).1.mp hd
  refine (hsum.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans ?_
  rw [← traceIn_adjoint_comp_re (A x).adjoint b, ContinuousLinearMap.adjoint_adjoint,
    ← htr.2.2, traceIn_adjoint_comp_re, ← h]
  exact pow_le_pow_left₀ (norm_nonneg _) (P.le_opNorm x) 2

variable {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (K : Set V) [CompactSpace K]

/-- A family supported in a common compact set with uniform estimates on
all derivatives in the test variable. -/
structure BoundedSmoothTests (I : Type*) (K : Set V) where
  f : I → V → ℂ
  smooth : ∀ i, ContDiff ℝ ∞ (f i)
  support : ∀ i x, x ∉ K → f i x = 0
  bounded : ∀ k : ℕ, ∃ C : ℝ, ∀ i x, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ C

namespace BoundedSmoothTests
variable {K} (F : BoundedSmoothTests I K)

/-- The tests restricted to the common compact set. -/
def restrict (i : I) : C(K,ℂ) := ⟨fun x => F.f i x, (F.smooth i).continuous.comp continuous_subtype_val⟩

omit [CompactSpace K] in
private theorem combination_smooth (a : ℓ¹(I,ℂ)) :
    ContDiff ℝ ∞ (fun x => ∑' i, a i • F.f i x) := by
  choose C hC using F.bounded
  have hs : Summable (fun i => ‖a i‖) := by simpa using a.2.summable
  refine contDiff_tsum (𝕜 := ℝ) (f := fun i x => a i • F.f i x)
    (v := fun k i => ‖a i‖ * C k) (fun i => (F.smooth i).const_smul _)
    (fun k _ => hs.mul_right _) ?_
  intro k i x _
  rw [iteratedFDeriv_const_smul_apply' ((F.smooth i).of_le (by simp)).contDiffAt, norm_smul]
  exact mul_le_mul_of_nonneg_left (hC k i x) (norm_nonneg _)

omit [CompactSpace K] in
private theorem hasSum_combination (a : ℓ¹(I,ℂ)) (x : V) :
    Summable fun i => a i • F.f i x := by
  obtain ⟨C,hC⟩ := F.bounded 0
  have hs : Summable (fun i => ‖a i‖) := by simpa using a.2.summable
  refine Summable.of_norm <| Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_)
    (hs.mul_right C)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (by simpa using hC i x) (norm_nonneg _)

/-- Absolutely summable linear combinations, restricted to the common compact set. -/
def combine : ℓ¹(I,ℂ) →L[ℂ] C(K,ℂ) := by
  let C := (F.bounded 0).choose
  have hC : ∀ i x, ‖iteratedFDeriv ℝ 0 (F.f i) x‖ ≤ C := (F.bounded 0).choose_spec
  let L : ℓ¹(I,ℂ) →ₗ[ℂ] C(K,ℂ) := {
    toFun a := ⟨fun x => ∑' i, a i • F.f i x,
      (F.combination_smooth a).continuous.comp continuous_subtype_val⟩
    map_add' := fun a b => ContinuousMap.ext fun x => by
      change ∑' i, (a i + b i) • F.f i x = _
      simp_rw [add_smul]
      exact (F.hasSum_combination a x).tsum_add (F.hasSum_combination b x)
    map_smul' := fun c a => ContinuousMap.ext fun x => by
      change ∑' i, (c * a i) • F.f i x = _
      simp_rw [mul_smul]
      exact (F.hasSum_combination a x).tsum_const_smul c }
  refine L.mkContinuous |C| fun a => (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
  have hs : HasSum (fun i => ‖a i‖) ‖a‖ := by simpa using lp.hasSum_norm (p := 1) (by simp) a
  rw [mul_comm]
  refine (norm_tsum_le_tsum_norm (F.hasSum_combination a x).norm).trans ?_
  refine ((F.hasSum_combination a x).norm.tsum_le_tsum (fun i => ?_)
    (hs.mul_right |C|).summable).trans_eq (hs.mul_right |C|).tsum_eq
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((by simpa using hC i x : ‖F.f i x‖ ≤ C).trans (le_abs_self _))
    (norm_nonneg _)

theorem combine_single [DecidableEq I] (i : I) : F.combine (lp.single 1 i 1) = F.restrict i := by
  classical
  apply ContinuousMap.ext
  intro x
  change ∑' j, (lp.single (E := fun _ : I => ℂ) 1 i 1) j • F.f j x = F.f i x
  rw [tsum_eq_single i]
  · simp
  · intro j hj
    rw [lp.single_apply_ne _ _ _ hj, zero_smul]

/-- Individual Hilbert–Schmidt smoothing for every smooth supported test
implies a single bound throughout a bounded smooth family. -/
theorem uniform (ρ : C(K,ℂ) →L[ℂ] H →L[ℂ] H)
    (hρ : ∀ f : V → ℂ, ∀ hf : ContDiff ℝ ∞ f, (∀ x, x ∉ K → f x = 0) →
      IsHilbertSchmidt (ρ ⟨fun x => f x, hf.continuous.comp continuous_subtype_val⟩))
    {ι : Type*} (b : HilbertBasis ι ℂ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ s : Finset ι,
      ∑ j ∈ s, ‖(ρ (F.restrict i)).adjoint (b j)‖ ^ 2 ≤ C ^ 2 := by
  classical
  have h (a : ℓ¹(I,ℂ)) : IsHilbertSchmidt ((ρ ∘L F.combine) a) := by
    apply hρ _ (F.combination_smooth a)
    intro x hx
    simp [fun i => F.support i x hx]
  obtain ⟨C,hC,hb⟩ := hilbertSchmidt_adjoint_uniform _ h b
  refine ⟨C,hC,fun i s => ?_⟩
  have h' := hb (lp.single 1 i 1) s
  rw [ContinuousLinearMap.comp_apply,F.combine_single,lp.norm_single (by simp),norm_one,mul_one] at h'
  exact h'

end BoundedSmoothTests
end Langlands.Analysis.OperatorIdeals
