import Langlands.Global.OpenCellUnfolding

/-! # Double unfolding of a periodized indicator -/

noncomputable section
open MeasureTheory
open scoped ENNReal Pointwise

namespace Langlands.Global.OpenCell

universe u v w z

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {U : Type v} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
  [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]
  {V : Type w} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
  [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem test_bound (Γ : Subgroup G) [DiscreteTopology Γ] {K H X : Set G}
    (hK : IsCompact K) (hH : IsCompact H) (hX : IsCompact X) (a : G) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ h ∈ H, ∀ x ∈ X,
      (∑' g : Γ, K.indicator (fun _ => (1 : ℝ≥0∞)) (h⁻¹ * g.val * x * a)) ≤ C := by
  classical
  have hfin : (Subtype.val ⁻¹' (H * K * {a⁻¹} * X⁻¹) : Set Γ).Finite :=
    (Subgroup.isClosed_of_discreteTopology.isClosedEmbedding_subtypeVal.isCompact_preimage
      (((hH.mul hK).mul isCompact_singleton).mul hX.inv)).finite_of_discrete
  refine ⟨∑ _ ∈ hfin.toFinset, 1, by simp, ?_⟩
  intro h hh x hx
  rw [tsum_eq_sum (s := hfin.toFinset)]
  · exact Finset.sum_le_sum fun g _ => by
      by_cases hg : h⁻¹ * g.val * x * a ∈ K <;> simp [hg]
  · intro g hg
    apply Set.indicator_of_notMem
    intro hmem
    apply hg
    rw [Set.Finite.mem_toFinset, Set.mem_preimage]
    have hprod := Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul hh hmem)
      (Set.mem_singleton a⁻¹)) (show x⁻¹ ∈ X⁻¹ by simpa using hx)
    simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] using hprod

private theorem integral_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : NullMeasurableSet s μ) {f : α → ℝ≥0∞} {C : ℝ≥0∞}
    (hf : ∀ x ∈ s, f x ≤ C) : (∫⁻ x in s, f x ∂μ) ≤ C * μ s := by
  calc
    _ ≤ ∫⁻ _ in s, C ∂μ := lintegral_mono_ae ((ae_restrict_mem₀ hs).mono hf)
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]

private theorem double_tsum {ι α β : Type*} [Countable ι]
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [SFinite ν]
    (f : ι → α × β → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ y, ∫⁻ x, ∑' i, f i (y,x) ∂ν ∂μ) = ∑' i, ∫⁻ y, ∫⁻ x, f i (y,x) ∂ν ∂μ := by
  rw [← lintegral_tsum (fun i => (hf i).lintegral_prod_right'.aemeasurable)]
  apply lintegral_congr
  intro y
  exact lintegral_tsum fun i => ((hf i).comp measurable_prodMk_left).aemeasurable

omit [SecondCountableTopology U] [SecondCountableTopology V] in
private theorem translated_integral (Δ : Subgroup U) [Countable Δ] (Λ : Subgroup V) [Countable Λ]
    {du : Measure U} [du.IsMulLeftInvariant] [SFinite du]
    {dv : Measure V} [dv.IsMulLeftInvariant] {S : Set U} {T : Set V}
    (hS : IsFundamentalDomain Δ S du) (hT : IsFundamentalDomain Λ T dv)
    (f : V × U → ℝ≥0∞) (hf : Measurable f) :
    (∑' l : Λ, ∑' d : Δ, ∫⁻ y in T, ∫⁻ x in S, f (l • y,d • x) ∂du ∂dv) =
      ∫⁻ y, ∫⁻ x, f (y,x) ∂du ∂dv := by
  rw [hT.lintegral_eq_tsum'']
  refine tsum_congr fun l => ?_
  have hm (d : Δ) : Measurable fun p : V × U => f (l • p.1,d • p.2) :=
    hf.comp ((measurable_fst.const_smul l).prodMk (measurable_snd.const_smul d))
  rw [← lintegral_tsum (μ := dv.restrict T)
    (fun d => ((hm d).lintegral_prod_right' (ν := du.restrict S)).aemeasurable)]
  apply lintegral_congr
  intro y
  exact (hS.lintegral_eq_tsum'' (fun x => f (l • y,x))).symm

omit [SecondCountableTopology G] [IsTopologicalGroup U] [IsTopologicalGroup V]
  [SecondCountableTopology V] in
private theorem period_eq (Γ : Subgroup G) [Countable Γ] [DiscreteTopology Γ]
    (i : U →* G) (hi : Continuous i) (du : Measure U) [SFinite du]
    {S : Set U} (hs : NullMeasurableSet S du) (hsc : IsCompact (closure S)) (hsf : du S ≠ ∞)
    {K : Set G} (hK : IsCompact K) (a : G) (j : V →* G) (hj : Continuous j) (ν : Measure V) :
    (∫ h, ∫ x in S, (∑' g : Γ, K.indicator (fun _ => (1 : ℝ)) (h⁻¹ * g.val * i x * a))
        ∂du ∂(ν.map j)) =
      (∫⁻ y, ∫⁻ x in S, (∑' g : Γ, K.indicator (fun _ => (1 : ℝ≥0∞))
        ((j y)⁻¹ * g.val * i x * a)) ∂du ∂ν).toReal := by
  classical
  let F : G × U → ℝ≥0∞ := fun p =>
    ∑' g : Γ, K.indicator (fun _ => (1 : ℝ≥0∞)) (p.1⁻¹ * g.val * i p.2 * a)
  have hF : Measurable F := by
    refine Measurable.tsum fun g => ?_
    exact (measurable_const.indicator hK.measurableSet).comp
      (((continuous_fst.inv.mul continuous_const).mul (hi.comp continuous_snd)).mul
        continuous_const).measurable
  have hb (h : G) : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ x ∈ S, F (h,x) ≤ C := by
    obtain ⟨C,hC,hb⟩ := test_bound Γ hK (isCompact_singleton (x := h)) (hsc.image hi) a
    exact ⟨C,hC,fun x hx => hb h rfl (i x) ⟨x,subset_closure hx,rfl⟩⟩
  have heq (h : G) : (∫ x in S, (∑' g : Γ, K.indicator (fun _ => (1 : ℝ))
      (h⁻¹ * g.val * i x * a)) ∂du) = (∫⁻ x in S, F (h,x) ∂du).toReal := by
    obtain ⟨C,hC,hb⟩ := hb h
    rw [← integral_toReal (f := fun x => F (h,x)) ((hF.comp measurable_prodMk_left).aemeasurable)
      ((ae_restrict_mem₀ hs).mono fun x hx => (hb x hx).trans_lt hC)]
    apply integral_congr_ae
    filter_upwards with x
    unfold F
    rw [ENNReal.tsum_toReal_eq]
    · exact tsum_congr fun g => by
        by_cases hmem : h⁻¹ * g.val * i x * a ∈ K <;> simp [hmem]
    · intro g
      by_cases hmem : h⁻¹ * g.val * i x * a ∈ K <;> simp [hmem]
  have hm := hF.lintegral_prod_right' (ν := du.restrict S)
  simp_rw [heq]
  rw [integral_toReal hm.aemeasurable, lintegral_map hm hj.measurable]
  filter_upwards with h
  obtain ⟨C,hC,hb⟩ := hb h
  exact (integral_bound hs hb).trans_lt (ENNReal.mul_lt_top hC (lt_top_iff_ne_top.mpr hsf))

/-- Integrate the rational factors over the full groups in the two outer directions. -/
theorem double_unfolding : UnfoldingStatement.{u,v,w,z} := by
  intro G _ _ _ _ _ _ _ U _ _ _ _ _ _ V _ _ _ _ _ _ Γ _ _ Δ _ Λ _ i j hi hj du _ _ dv _ _
    S T hS hT hsc hsf htc htf K hK a τ _ b φ hinj hφ hcover
  rw [period_eq Γ i hi du hS.nullMeasurableSet hsc hsf hK a j hj]
  let f : G → V × U → ℝ≥0∞ := fun g p =>
    K.indicator (fun _ => (1 : ℝ≥0∞)) ((j p.1)⁻¹ * g * i p.2 * a)
  have hf (g : G) : Measurable (f g) :=
    (measurable_const.indicator hK.measurableSet).comp
      ((((hj.comp continuous_fst).inv.mul continuous_const).mul
        (hi.comp continuous_snd)).mul continuous_const).measurable
  let P := ∫⁻ y in T, ∫⁻ x in S, ∑' g : Γ, f g (y,x) ∂du ∂dv
  have hP : P < ∞ := by
    obtain ⟨C,hC,hbound⟩ := test_bound Γ hK (htc.image hj) (hsc.image hi) a
    refine lt_of_le_of_lt (integral_bound hT.nullMeasurableSet (C := C * du S) ?_)
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top hC (lt_top_iff_ne_top.mpr hsf))
        (lt_top_iff_ne_top.mpr htf))
    intro y hy
    apply integral_bound hS.nullMeasurableSet
    exact fun x hx => hbound (j y) ⟨y,subset_closure hy,rfl⟩ (i x) ⟨x,subset_closure hx,rfl⟩
  let M := fun t => ∫⁻ y, ∫⁻ x, f (b t) (y,x) ∂du ∂dv
  have hu : P = ∑' t, M t := by
    unfold P
    rw [double_tsum (dv.restrict T) (du.restrict S) (fun g : Γ => f g) (fun g => hf g)]
    have hrange : Function.support
        (fun g : Γ => ∫⁻ y in T, ∫⁻ x in S, f g (y,x) ∂du ∂dv) ⊆ Set.range φ := by
      refine Function.support_subset_iff'.2 fun g hg => ?_
      have hz (y : V) (x : U) : f g (y,x) = 0 :=
        Set.indicator_of_notMem (fun h => hg (hcover g y x h)) _
      simp [hz]
    rw [← hinj.tsum_eq hrange, ENNReal.tsum_prod']
    refine tsum_congr fun t => ?_
    rw [ENNReal.tsum_prod']
    unfold M
    rw [← translated_integral Δ Λ hS hT (f (b t)) (hf _)]
    refine tsum_congr fun l => tsum_congr fun d => ?_
    apply lintegral_congr
    intro y
    apply lintegral_congr
    intro x
    simp only [f, hφ, Subgroup.smul_def, smul_eq_mul, map_mul, mul_inv_rev, mul_assoc]
  change P.toReal = ∑' t, (M t).toReal
  rw [hu]
  exact ENNReal.tsum_toReal_eq (fun t => ne_of_lt
    ((ENNReal.le_tsum (f := M) t).trans_lt (hu ▸ hP : (∑' s, M s) < ∞)))

end Langlands.Global.OpenCell
