import Langlands.Analysis.HolomorphicFamilyFiniteRank
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Instances.Matrix

/-! # Derivatives of holomorphic families of finite rank -/

noncomputable section

open Set Filter Topology

set_option autoImplicit false

namespace Langlands.Analysis

universe u v

variable {ι : Type u} {X : Type v}

/-- A family with pointwise holomorphic entries on a connected open domain has a uniform
rank bound there if its spans are finite-dimensional on a nonempty open part of the domain. -/
theorem exists_uniform_finrank_span_of_holomorphic_family {n : ℕ}
    (g : (Fin n → ℂ) → ι → X → ℂ)
    {B O : Set (Fin n → ℂ)} (hB : IsOpen B) (hBc : IsPreconnected B)
    (hhol : ∀ i x, DifferentiableOn ℂ (fun s => g s i x) B)
    (hO : IsOpen O) (hne : (B ∩ O).Nonempty)
    (hfin : ∀ s ∈ B ∩ O, FiniteDimensional ℂ (Submodule.span ℂ (range (g s)))) :
    ∃ k : ℕ, ∀ s ∈ B, FiniteDimensional ℂ (Submodule.span ℂ (range (g s))) ∧
      Module.finrank ℂ (Submodule.span ℂ (range (g s))) ≤ k := by
  classical
  let det (k : ℕ) (z : Fin (k + 1) → ι) (x : Fin (k + 1) → X) (s : Fin n → ℂ) : ℂ :=
    (Matrix.of fun i j => g s (z i) (x j)).det
  have hdet (k : ℕ) (z : Fin (k + 1) → ι) (x : Fin (k + 1) → X) :
      DifferentiableOn ℂ (det k z x) B := by
    simp only [det, Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    refine DifferentiableOn.fun_sum fun σ _ => (differentiableOn_const _).mul ?_
    have hprod : (fun s => ∏ i, g s (z (σ i)) (x i)) = ∏ i, fun s => g s (z (σ i)) (x i) := by
      ext s
      simp [Finset.prod_apply]
    rw [hprod]
    exact Finset.prod_induction _ (fun f => DifferentiableOn ℂ f B) (fun _ _ ha hb => ha.mul hb)
      (differentiableOn_const (1 : ℂ)) fun _ _ => hhol _ _
  let U := B ∩ O
  have hUo : IsOpen U := hB.inter hO
  have : Nonempty U := hne.to_subtype
  have : LocallyCompactSpace U := hUo.locallyCompactSpace
  let A : ℕ → Set U := fun k => {t | ∀ z x, det k z x t.val = 0}
  have hAc (k : ℕ) : IsClosed (A k) := by
    simp only [A, ofPred_forall]
    refine isClosed_iInter fun z => isClosed_iInter fun x => isClosed_eq ?_ continuous_const
    exact (hdet k z x).continuousOn.comp_continuous continuous_subtype_val fun t => t.2.1
  have hAU : ⋃ k, A k = univ := by
    refine eq_univ_of_forall fun t => mem_iUnion.mpr ?_
    have := hfin t.val t.2
    exact ⟨_, fun z x => det_eq_zero_of_finrank_span_le (g t.val) le_rfl z x⟩
  obtain ⟨k, t, ht⟩ := nonempty_interior_of_iUnion_of_closed hAc hAU
  refine ⟨k, fun s hs => finrank_span_le_of_forall_det_eq_zero (g s) k (fun z x => ?_)⟩
  have hV : Subtype.val '' interior (A k) ∈ 𝓝 t.val :=
    (hUo.isOpenMap_subtype_val _ isOpen_interior).mem_nhds ⟨t, ht, rfl⟩
  have h0 : det k z x =ᶠ[𝓝 t.val] 0 := by
    filter_upwards [hV] with _ hs
    obtain ⟨t', ht', rfl⟩ := hs
    exact interior_subset ht' z x
  exact Meromorphic.eqOn_zero_of_isPreconnected_of_eventuallyEq_zero (hdet k z x) hB hBc
    t.2.1 h0 hs

private theorem finrank_span_deriv_le {g : ℂ → ι → X → ℂ} {U : Set ℂ} {k : ℕ}
    (hU : IsOpen U) (hd : ∀ i x, DifferentiableOn ℂ (fun t => g t i x) U)
    (hfin : ∀ t ∈ U, FiniteDimensional ℂ (Submodule.span ℂ (range (g t))) ∧
      Module.finrank ℂ (Submodule.span ℂ (range (g t))) ≤ k)
    (s : ℂ) (hs : s ∈ U) :
    let g' := fun i x => deriv (fun t => g t i x) s
    FiniteDimensional ℂ (Submodule.span ℂ (range g')) ∧
      Module.finrank ℂ (Submodule.span ℂ (range g')) ≤ k + k := by
  classical
  refine finrank_span_le_of_forall_det_eq_zero _ (k + k) (fun z x => ?_)
  let Δ (t : ℂ) (i : ι) (y : X) := slope (fun r => g r i y) s t
  have hzero (t : ℂ) (ht : t ∈ U) :
      (Matrix.of fun i j => Δ t (z i) (x j)).det = 0 := by
    let V := Submodule.span ℂ (range (g s))
    let W := Submodule.span ℂ (range (g t))
    have : FiniteDimensional ℂ V := (hfin s hs).1
    have : FiniteDimensional ℂ W := (hfin t ht).1
    have hsub : Submodule.span ℂ (range (Δ t)) ≤ V ⊔ W := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      change (t - s)⁻¹ • (g t i - g s i) ∈ V ⊔ W
      exact (V ⊔ W).smul_mem _ ((V ⊔ W).sub_mem
        ((le_sup_right : W ≤ V ⊔ W) (Submodule.subset_span (mem_range_self i)))
        ((le_sup_left : V ≤ V ⊔ W) (Submodule.subset_span (mem_range_self i))))
    have : FiniteDimensional ℂ (Submodule.span ℂ (range (Δ t))) :=
      Submodule.finiteDimensional_of_le hsub
    exact det_eq_zero_of_finrank_span_le (Δ t)
      ((Submodule.finrank_mono hsub).trans ((Submodule.finrank_add_le_finrank_add_finrank V W).trans
        (Nat.add_le_add (hfin s hs).2 (hfin t ht).2))) z x
  have hlim : Tendsto (fun t => Matrix.of fun i j => Δ t (z i) (x j)) (𝓝[≠] s)
      (𝓝 (Matrix.of fun i j => deriv (fun t => g t (z i) (x j)) s)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    exact ((hd (z i) (x j)).differentiableAt (hU.mem_nhds hs)).hasDerivAt.tendsto_slope
  have hcont : Continuous fun M : Matrix (Fin (k + k + 1)) (Fin (k + k + 1)) ℂ => M.det :=
    continuous_id.matrix_det
  refine tendsto_nhds_unique_of_eventuallyEq (hcont.continuousAt.tendsto.comp hlim)
    (tendsto_const_nhds (x := (0 : ℂ))) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hs)] with t ht using hzero t ht

/-- For a pointwise holomorphic family on an open subset of `ℂ` with uniformly bounded
rank, the span of each pointwise iterated derivative is finite-dimensional. -/
def HolomorphicFamilyFiniteRankDerivativeStatement : Prop :=
  ∀ (g : ℂ → ι → X → ℂ) (U : Set ℂ) (k : ℕ), IsOpen U →
    (∀ i x, DifferentiableOn ℂ (fun t => g t i x) U) →
    (∀ t ∈ U, FiniteDimensional ℂ (Submodule.span ℂ (range (g t))) ∧
      Module.finrank ℂ (Submodule.span ℂ (range (g t))) ≤ k) →
    ∀ (m : ℕ) (s : ℂ), s ∈ U →
      let g' := fun i x => iteratedDeriv m (fun t => g t i x) s
      FiniteDimensional ℂ (Submodule.span ℂ (range g')) ∧
        Module.finrank ℂ (Submodule.span ℂ (range g')) ≤ 2 ^ m * k

theorem holomorphicFamilyFiniteRankDerivative :
    HolomorphicFamilyFiniteRankDerivativeStatement (ι := ι) (X := X) := by
  intro g U k hU hd hfin m
  induction m with
  | zero =>
    intro s hs
    dsimp only
    simp only [pow_zero, one_mul]
    exact hfin s hs
  | succ m hm =>
    let g' (t : ℂ) (i : ι) (x : X) := iteratedDeriv m (fun r => g r i x) t
    have hhol (i : ι) (x : X) : DifferentiableOn ℂ (fun t => g' t i x) U := by
      have h := ((hd i x).analyticOnNhd hU).iterated_deriv m
      rw [← iteratedDeriv_eq_iterate] at h
      exact h.differentiableOn
    intro s hs
    have h := finrank_span_deriv_le hU hhol hm s hs
    dsimp only
    rw [pow_succ, Nat.mul_right_comm, Nat.mul_two]
    have he : (fun i x => iteratedDeriv (m + 1) (fun t => g t i x) s) =
        fun i x => deriv (fun t => g' t i x) s := by
      funext i x
      exact congrFun iteratedDeriv_succ s
    rw [he]
    exact h

end Langlands.Analysis
