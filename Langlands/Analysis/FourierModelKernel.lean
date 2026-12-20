import Langlands.Analysis.SchwartzModelKernel
import Langlands.Analysis.SchwartzPartialFourier

/-! # Partial Fourier transforms on affine slices of a compact model -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open scoped FourierTransform ContDiff SchwartzMap

namespace Langlands.Analysis.OperatorIdeals.SchwartzModelKernel

variable {V U E X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedAddCommGroup E] [TopologicalSpace X] [CompactSpace X]

section Slice
variable [NormedSpace ℝ U] [NormedSpace ℝ E] (L : C(X × X, V →L[ℝ] U)) (u : C(X × X,U))
  (Φ : 𝓢(U × E, ℂ))

private theorem slice_bound (q k : ℕ) : ∃ C : ℝ, ∀ (ξ : E) (a : X × X) (v : V),
    (1 + ‖ξ‖) ^ q * ‖iteratedFDeriv ℝ k (fun w => Φ (L a w + u a, ξ)) v‖ ≤ C := by
  refine ⟨(2 ^ q * (Finset.Iic (q,k)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) Φ) *
    ‖L‖ ^ k, fun ξ a v => ?_⟩
  let A := (ContinuousLinearMap.inl ℝ U E).comp (L a)
  let f : U × E → ℂ := fun z => Φ (z + (u a, ξ))
  have he : (fun w => Φ (L a w + u a, ξ)) = f ∘ A := by
    ext w
    simp [f,A]
  have hf : ContDiff ℝ ∞ f := (Φ.smooth ⊤).comp (contDiff_id.add contDiff_const)
  rw [he, A.iteratedFDeriv_comp_right hf v (by simp)]
  let z := (L a v + u a, ξ)
  have hv : iteratedFDeriv ℝ k f (A v) = iteratedFDeriv ℝ k Φ z := by
    change iteratedFDeriv ℝ k (fun y => Φ (y + (u a, ξ))) (A v) = _
    rw [iteratedFDeriv_comp_add_right]
    simp [A,z]
  rw [hv]
  have hA : ‖A‖ ≤ ‖L‖ := by
    exact ((ContinuousLinearMap.inl ℝ U E).opNorm_comp_le (L a)).trans
      ((mul_le_mul (ContinuousLinearMap.norm_inl_le_one ℝ U E) (L.norm_coe_le_norm a)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hb := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ k Φ z) (fun _ => A)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hb
  have hξ : ‖ξ‖ ≤ ‖z‖ := norm_snd_le z
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add_right hξ 1) q)
    hb (norm_nonneg _) (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (q,k))
    le_rfl le_rfl Φ z) (pow_le_pow_left₀ (norm_nonneg _) hA k) (by positivity) (by positivity)

/-- Restriction of a joint Schwartz function to a compact family of affine slices. -/
def ofAffine {K : Set V} (hs : ∀ a v, v ∉ K → ∀ ξ, Φ (L a v + u a, ξ) = 0) :
    SchwartzModelKernel X E K where
  f ξ a v := Φ (L a v + u a, ξ)
  joint := by fun_prop
  smooth ξ a := (Φ.smooth ⊤).comp (by fun_prop)
  support ξ a v hv := hs a v hv ξ
  decay := slice_bound L u Φ

omit [NormedSpace ℝ E] in
/-- A continuous family of left inverses gives a single compact support
for all the slices before and after Fourier transformation. -/
theorem exists_slice_support (f : U × E → ℂ) (hc : HasCompactSupport f)
    (R : C(X × X, U →L[ℝ] V))
    (hR : ∀ a v, R a (L a v) = v) :
    ∃ K : Set V, IsCompact K ∧ ∀ a v, v ∉ K → ∀ t, f (L a v + u a, t) = 0 := by
  let g : (X × X) × (U × E) → V := fun z => R z.1 (z.2.1 - u z.1)
  have hg : Continuous g := by unfold g; fun_prop
  have h : IsCompact (tsupport f) := hc
  refine ⟨_, (isCompact_univ.prod h).image hg, fun a v hv t => ?_⟩
  by_contra hne
  apply hv
  refine ⟨(a, L a v + u a, t), ⟨Set.mem_univ _, subset_tsupport f hne⟩, ?_⟩
  simp [g,hR]

end Slice

variable [InnerProductSpace ℝ U] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ U] [FiniteDimensional ℝ E]
  [MeasurableSpace U] [BorelSpace U] [MeasurableSpace E] [BorelSpace E]
  (L : C(X × X, V →L[ℝ] U)) (u : C(X × X,U))
  (f : U × E → ℂ) (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f)
  {K : Set V} (hs : ∀ a v, v ∉ K → ∀ t, f (L a v + u a, t) = 0)

/-- Fourier transformation in the last variable leaves the common support
restriction on the fibre unchanged. -/
def ofFourier : SchwartzModelKernel X E K :=
  ofAffine L u (SchwartzPartialFourier.transform (hc.toSchwartzMap hf)) (by
    intro a v hv ξ
    rw [SchwartzPartialFourier.transform_apply,Real.fourier_eq']
    simp [hs a v hv])

@[simp]
theorem ofFourier_apply (ξ : E) (a : X × X) (v : V) :
    (ofFourier L u f hc hf hs).f ξ a v = 𝓕 (fun t => f (L a v + u a,t)) ξ :=
  SchwartzPartialFourier.transform_apply _ _ _

end Langlands.Analysis.OperatorIdeals.SchwartzModelKernel
