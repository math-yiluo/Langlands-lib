import Langlands.Endoscopy.GlobalPacket.Exhaustion.CompactSlices
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Projection onto a finite span of slices -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

private theorem projection_approx {Y E : Type} [TopologicalSpace Y] [CompactSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (F : C(Y,E)) (N : Submodule ℂ C(Y,E))
    (hc : IsClosed (N : Set C(Y,E)))
    (h : ∀ v ∈ Submodule.span ℂ (Set.range F),
      ∃ g ∈ N, ∀ y, g y = ⟪v, F y⟫_ℂ • v) : F ∈ N := by
  classical
  change F ∈ (N : Set C(Y,E))
  rw [← hc.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨s, hs, hf, hcov⟩ := (isCompact_range F.continuous).finite_cover_balls hε
  let K := Submodule.span ℂ s
  have : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ hf
  let b := stdOrthonormalBasis ℂ K
  choose g hg he using fun i => h (b i) (Submodule.span_mono hs (b i).property)
  refine ⟨∑ i, g i, N.sum_mem fun i _ => hg i, ?_⟩
  rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
  intro y
  have hp : (∑ i, g i) y = K.starProjection (F y) := by
    rw [b.starProjection_eq_sum_rankOne]
    simp only [ContinuousMap.sum_apply, sum_apply, he,
      InnerProductSpace.rankOne_apply]
  rw [ContinuousMap.sub_apply, hp, ← dist_eq_norm, K.dist_starProjection_eq_infDist]
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hcov (Set.mem_range_self y))
  obtain ⟨hxs, hd⟩ := Set.mem_iUnion.mp hx
  exact lt_of_le_of_lt (Metric.infDist_le_dist_of_mem (show x ∈ K from Submodule.subset_span hxs)) hd

private theorem integral_in_closed {X E : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (N : Submodule ℂ E)
    (hc : IsClosed (N : Set E)) (g : X → E) (hg : Continuous g) (hm : ∀ x, g x ∈ N) :
    (∫ x, g x ∂μ) ∈ N := by
  have : CompleteSpace N := hc.completeSpace_coe
  let k : X → N := fun x => ⟨g x, hm x⟩
  have hk : Continuous k := hg.subtype_mk _
  have hi : Integrable k μ := hk.integrable_of_hasCompactSupport (.of_compactSpace _)
  change (∫ x, N.subtypeL (k x) ∂μ) ∈ N
  rw [N.subtypeL.integral_comp_comm hi]
  exact (∫ x, k x ∂μ).property

theorem compactSlices : CompactSlicesStatement := by
  intro X Y _ _ _ _ _ _ _ _ μ _ f F hF
  let V := Submodule.span ℂ {g : C(Y,Lp ℂ 2 μ) | ∃ (x : X) (a : Y),
    ∀ y, g y = f y x • F a}
  let N := V.topologicalClosure
  apply projection_approx F N V.isClosed_topologicalClosure
  intro v hv
  let T : C(X,ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ
  have hsub : Submodule.span ℂ (Set.range F) ≤ T.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact ⟨f a, (hF a).symm⟩
  obtain ⟨u, hu⟩ := hsub hv
  let p (x : X) : Lp ℂ 2 μ →ₗ[ℂ] C(Y,Lp ℂ 2 μ) :=
    { toFun w := ⟨fun y => f y x • w, by fun_prop⟩
      map_add' w z := by ext1; simp [smul_add]
      map_smul' c w := by ext1; simp [smul_comm c] }
  have hp (x : X) : p x v ∈ N := by
    suffices Submodule.span ℂ (Set.range F) ≤ V.comap (p x) from
      V.le_topologicalClosure (this hv)
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact Submodule.subset_span ⟨x, a, fun _ => rfl⟩
  let g : X → C(Y,Lp ℂ 2 μ) := fun x => conj (u x) • p x v
  have hg : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : X × Y => conj (u z.1) • f z.2 z.1 • v)
    fun_prop
  have hi : Integrable g μ := hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨∫ x, g x ∂μ, integral_in_closed μ N V.isClosed_topologicalClosure g hg
    (fun x => N.smul_mem _ (hp x)), ?_⟩
  intro y
  have he : ⟪v, F y⟫_ℂ = ∫ x, conj (u x) * f y x ∂μ := by
    rw [← hu, hF, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ u,
      ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ (f y)] with x hx hy
    change ⟪ContinuousMap.toLp 2 μ ℂ u x, ContinuousMap.toLp 2 μ ℂ (f y) x⟫_ℂ = _
    rw [hx, hy, RCLike.inner_apply, mul_comm]
  rw [ContinuousMap.integral_apply hi, he, ← integral_smul_const]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => (mul_smul (conj (u x)) (f y x) v).symm

end Langlands.Endoscopy.GlobalPacket.Exhaustion
