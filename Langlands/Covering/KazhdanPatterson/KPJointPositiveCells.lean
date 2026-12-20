import Langlands.Covering.KazhdanPatterson.KPJointCellRows
import Langlands.Analysis.HilbertSchmidtProductTraceClassProof

/-! # A converse cutoff criterion for positive squares -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace
namespace Langlands.KazhdanPatterson.RankTwoMoments.PeriodCells
open Langlands.Analysis.OperatorIdeals KernelDiagonal
open private integral_sq_norm_L2 from Langlands.Analysis.TraceClassKernelDiagonalProof
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (B : PeriodCells X)
    {μ : Measure X} [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- Existence of the specified diagonal as an almost everywhere cell limit. -/
def HasLimit (T : H →L[ℂ] H) (d : X → ℂ) : Prop :=
  ∀ᵐ x ∂μ, Tendsto (fun m => inner ℂ (B.vector μ m x) (T (B.vector μ m x))) atTop (𝓝 (d x))

variable {B} {S T Q : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {d g : X → ℂ}

theorem HasLimit.diagonal (h : B.HasLimit T d) : B.diagonal T =ᵐ[μ] d :=
  h.mono fun _ hx => hx.limUnder_eq

theorem HasLimit.sub (h : B.HasLimit T d) (hQ : B.HasLimit Q g) (he : T = S + Q) :
    B.HasLimit S (fun x => d x - g x) := by
  filter_upwards [h, hQ] with x hx hy
  exact (hx.sub hy).congr' (Eventually.of_forall fun m => by
    simp only [he, add_apply, inner_add_right, add_sub_cancel_right])

variable [BorelSpace X]

/-- Bessel's inequality survives differentiation on a common full measure
set for any finite collection of basis vectors. -/
theorem HasLimit.bessel {ι : Type*} {v : ι → H} (h : B.HasLimit (S * S.adjoint) d)
    (hv : Orthonormal ℂ v) (s : Finset ι) :
    ∀ᵐ x ∂μ, ∑ i ∈ s, ‖S (v i) x‖ ^ 2 ≤ (d x).re := by
  have hall : ∀ᵐ x ∂μ, ∀ i ∈ s, Tendsto (fun m => inner ℂ (B.vector μ m x) (S (v i)))
      atTop (𝓝 (S (v i) x)) := by
    refine (ae_ball_iff s.countable_toSet).2 fun i _ => ?_
    simp_rw [inner_vector]
    exact B.ae_tendsto_average ((Lp.memLp (S (v i))).integrable (by norm_num))
  filter_upwards [hall, h] with x hx hd
  apply le_of_tendsto_of_tendsto' (tendsto_finsetSum s fun i hi => (hx i hi).norm.pow 2)
    (Complex.continuous_re.continuousAt.tendsto.comp hd)
  intro m
  change _ ≤ RCLike.re (inner ℂ (B.vector μ m x) (S (S.adjoint (B.vector μ m x))))
  have he (y z : H) : ‖inner ℂ y (S z)‖ = ‖inner ℂ z (S.adjoint y)‖ := by
    rw [norm_inner_symm, S.adjoint_inner_right]
  rw [← S.adjoint_inner_left, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp_rw [he]
  exact hv.sum_inner_products_le _

variable {α : Type*} {l : Filter α} [l.NeBot] {D : α → Set X}

/-- An upper bound only on the real parts suffices. The cutoffs need not be nested. -/
theorem HasLimit.isHilbertSchmidt (h : B.HasLimit (S * S.adjoint) d)
    (hm : ∀ i, MeasurableSet (D i)) (ho : Tendsto (fun i => μ (D i)ᶜ) l (𝓝 0))
    (hi : ∀ i, IntegrableOn d (D i) μ)
    {M : ℝ} (hb : ∀ᶠ i in l, (∫ x in D i, d x ∂μ).re ≤ M) : IsHilbertSchmidt S := by
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ H
  refine ⟨ι,b,summable_of_sum_le (c := M) (fun i => sq_nonneg _) (fun s => ?_)⟩
  let f := fun i x => ‖S (b i) x‖ ^ 2
  have hf (i : ι) : Integrable (f i) μ := (Lp.memLp (S (b i))).norm.integrable_sq
  have hg : Integrable (fun x => ∑ i ∈ s, f i x) μ := integrable_finsetSum _ fun i _ => hf i
  have ht : Tendsto (fun j => ∫ x in D j, ∑ i ∈ s, f i x ∂μ) l (𝓝 (∑ i ∈ s, ‖S (b i)‖ ^ 2)) := by
    have he := tendsto_const_nhds (x := ∫ x, ∑ i ∈ s, f i x ∂μ) |>.sub
      (hg.tendsto_setIntegral_nhds_zero (s := fun i => (D i)ᶜ) ho)
    rw [sub_zero, integral_finsetSum _ (fun i _ => hf i)] at he
    have he' (i : ι) : (∫ x, f i x ∂μ) = ‖S (b i)‖ ^ 2 := integral_sq_norm_L2 _
    simp_rw [he'] at he
    refine he.congr' (Eventually.of_forall fun j => ?_)
    simp only [← he']
    rw [← integral_finsetSum _ (fun i _ => hf i), sub_eq_iff_eq_add]
    exact (integral_add_compl (hm j) hg).symm
  apply le_of_tendsto ht
  filter_upwards [hb] with j hj
  apply le_trans _ hj
  change _ ≤ RCLike.re (∫ x in D j, d x ∂μ)
  rw [← integral_re (hi j)]
  exact integral_mono_ae hg.integrableOn (hi j).re (ae_restrict_of_ae (h.bessel b.orthonormal s))

/-- A positive square is trace class if the difference of the full and
complementary cutoff diagonals stays bounded above in real part. -/
theorem HasLimit.traceClass_of_difference (h : B.HasLimit T d) (hQ : B.HasLimit Q g)
    (he : T = S * S.adjoint + Q)
    (hm : ∀ i, MeasurableSet (D i)) (ho : Tendsto (fun i => μ (D i)ᶜ) l (𝓝 0))
    (hi : ∀ i, IntegrableOn d (D i) μ) (hg : ∀ i, IntegrableOn g (D i) μ)
    {M : ℝ} (hb : ∀ᶠ i in l, ((∫ x in D i, d x ∂μ) - ∫ x in D i, B.diagonal Q x ∂μ).re ≤ M) :
    IsTraceClass (S * S.adjoint) := by
  have hs := (h.sub hQ he).isHilbertSchmidt hm ho (fun i => (hi i).sub (hg i)) (M := M) (by
    filter_upwards [hb] with i h'
    rw [integral_sub (hi i) (hg i), ← integral_congr_ae (ae_restrict_of_ae hQ.diagonal)]
    exact h')
  exact hilbertSchmidtProductTraceClass H H _ _ (isHilbertSchmidt_adjoint S hs) hs

end Langlands.KazhdanPatterson.RankTwoMoments.PeriodCells
