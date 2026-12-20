import Langlands.Analysis.SmoothHilbertSchmidtFamily
import Langlands.Representation.Unitary.IntegratedOperator
import Mathlib.MeasureTheory.Group.Integral

/-! # Hilbert–Schmidt smoothing by averaging over a compact parameter space -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open MeasureTheory Set
open scoped Pointwise

namespace Langlands.Analysis.OperatorIdeals

variable {G H : Type*} [MeasurableSpace G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A strong integral of Hilbert–Schmidt operators followed on the right by
isometries is Hilbert–Schmidt if the family is continuously linearly parametrized
in operator norm by a Banach space and the parameter has integrable norm. -/
theorem isHilbertSchmidt_integral_comp_isometry {D : Type*} [NormedAddCommGroup D]
    [NormedSpace ℂ D] [CompleteSpace D] (μ : Measure G) (A : D →L[ℂ] H →L[ℂ] H)
    (ha : ∀ f, IsHilbertSchmidt (A f)) (d : G → D) (hd : Integrable d μ)
    (σ : G → H →L[ℂ] H) (hn : ∀ y w, ‖σ y w‖ = ‖w‖)
    (hi : ∀ w, Integrable (fun y => A (d y) (σ y w)) μ)
    (T : H →L[ℂ] H) (ht : ∀ w, T w = ∫ y, A (d y) (σ y w) ∂μ) :
    IsHilbertSchmidt T := by
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ H
  obtain ⟨C,hC,hb⟩ := hilbertSchmidt_adjoint_uniform A ha b
  let w (i : ι) := T.adjoint (b i)
  let p (i : ι) (y : G) := RCLike.re (inner ℂ (b i) (A (d y) (σ y (w i))))
  have hp (i : ι) : Integrable (p i) μ := ((hi (w i)).const_inner (𝕜 := ℂ) (b i)).re
  have he (i : ι) : ‖w i‖ ^ 2 = ∫ y, p i y ∂μ := by
    dsimp only [p]
    rw [integral_re ((hi (w i)).const_inner (b i)), integral_inner (hi (w i)), ← ht,
      ← ContinuousLinearMap.adjoint_inner_left]
    exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (w i)
  let B := ∫ y, C * ‖d y‖ ∂μ
  refine (isHilbertSchmidt_adjoint_iff T).mpr ⟨ι,b, summable_of_sum_le
    (fun i => sq_nonneg ‖w i‖) (c := B ^ 2) fun s => ?_⟩
  let S := ∑ i ∈ s, ‖w i‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hle : S ≤ B * Real.sqrt S := by
    calc
      S = ∫ y, ∑ i ∈ s, p i y ∂μ := by
        rw [integral_finsetSum s (fun i _ => hp i)]
        exact Finset.sum_congr rfl fun i _ => he i
      _ ≤ ∫ y, C * ‖d y‖ * Real.sqrt S ∂μ := by
        refine integral_mono (integrable_finsetSum s fun i _ => hp i)
          ((hd.norm.const_mul C).mul_const _) fun y => ?_
        calc
          ∑ i ∈ s, p i y ≤ ∑ i ∈ s, ‖(A (d y)).adjoint (b i)‖ * ‖w i‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            dsimp only [p]
            rw [← ContinuousLinearMap.adjoint_inner_left, ← hn y (w i)]
            exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
          _ ≤ _ := by
            apply (Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖(A (d y)).adjoint (b i)‖)
              (fun i => ‖w i‖)).trans
            apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg S)
            exact (Real.sqrt_le_sqrt (hb (d y) s)).trans_eq
              (Real.sqrt_sq (mul_nonneg hC (norm_nonneg _)))
      _ = _ := integral_mul_const _ _
  change S ≤ B ^ 2
  nlinarith [Real.sq_sqrt hS, sq_nonneg (B - Real.sqrt S)]

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [Group G]

/-- Continuous averages over a compact parameter space belong to the
Hilbert–Schmidt ideal and vary continuously linearly in operator norm. -/
def HasHilbertSchmidtAverages (ν : Measure X) (j : X → G) (σ : G →* H →L[ℂ] H) : Prop :=
  ∃ A : C(X, ℂ) →L[ℂ] H →L[ℂ] H, (∀ f, IsHilbertSchmidt (A f)) ∧
    ∀ f w, A f w = ∫ k, f k • σ (j k) w ∂ν

variable [T2Space X] [SecondCountableTopology X] [BorelSpace X]
  [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [BorelSpace G]

/-- Average the left translates of a compactly supported test against a
probability. Left invariance recovers the full integrated action. -/
theorem HasHilbertSchmidtAverages.integrated {ν : Measure X} [IsProbabilityMeasure ν]
    {j : X → G} {σ : G →* H →L[ℂ] H} (ha : HasHilbertSchmidtAverages ν j σ)
    (hj : Continuous j) (μ : Measure G) [μ.IsHaarMeasure] (hn : ∀ y w, ‖σ y w‖ = ‖w‖)
    (hc : ∀ w, Continuous fun y => σ y w) (g : G → ℂ) (hg : Continuous g)
    (hs : HasCompactSupport g) :
    IsHilbertSchmidt (integratedIsometricAction μ σ hn (fun w => (hc w).aestronglyMeasurable)
      g (hg.integrable_of_hasCompactSupport hs)) := by
  obtain ⟨A,hA,he⟩ := ha
  let m : C(G × X,G) := ⟨fun z => j z.2 * z.1, (hj.comp continuous_snd).mul continuous_fst⟩
  let d : C(G,C(X,ℂ)) := ((⟨g,hg⟩ : C(G,ℂ)).comp m).curry
  let L := (range j)⁻¹ * tsupport g
  have hL : IsCompact L := (isCompact_range hj).inv.mul hs
  have hz (y : G) (hy : y ∉ L) (k : X) : g (j k * y) = 0 := by
    by_contra hh
    exact hy (Set.mem_mul.mpr ⟨(j k)⁻¹, Set.mem_inv.mpr (by simp), j k * y,
      subset_tsupport g hh, inv_mul_cancel_left _ _⟩)
  have hd : Integrable d μ := by
    apply d.continuous.integrable_of_hasCompactSupport
    refine HasCompactSupport.of_support_subset_isCompact hL fun y hy => ?_
    by_contra h
    exact hy (ContinuousMap.ext (hz y h))
  let F (w : H) (y : G) (k : X) := g (j k * y) • σ (j k * y) w
  have hF (w : H) : Integrable (Function.uncurry (F w)) (μ.prod ν) := by
    have h : Continuous (Function.uncurry (F w)) :=
      (hg.comp m.continuous).smul ((hc w).comp m.continuous)
    apply h.integrable_of_hasCompactSupport
    refine HasCompactSupport.of_support_subset_isCompact (hL.prod isCompact_univ)
      fun z hz' => ⟨?_,mem_univ _⟩
    by_contra h'
    exact hz' (by simp only [Function.uncurry, F, hz z.1 h' z.2, zero_smul])
  have hrow (y : G) (w : H) : A (d y) (σ y w) = ∫ k, F w y k ∂ν := by
    rw [he]
    exact integral_congr_ae (Filter.Eventually.of_forall fun k => by
      dsimp only [F]
      rw [map_mul, ContinuousLinearMap.mul_apply]
      rfl)
  refine isHilbertSchmidt_integral_comp_isometry μ A hA d hd σ hn ?_ _ ?_
  · intro w
    simp_rw [hrow]
    exact (hF w).integral_prod_left
  · intro w
    simp_rw [hrow]
    rw [integral_integral_swap (hF w)]
    have hfix (k : X) : (∫ y, F w y k ∂μ) = ∫ y, g y • σ y w ∂μ :=
      integral_mul_left_eq_self (fun y => g y • σ y w) (j k)
    simp_rw [hfix]
    simp [integratedIsometricAction_apply]

end Langlands.Analysis.OperatorIdeals
