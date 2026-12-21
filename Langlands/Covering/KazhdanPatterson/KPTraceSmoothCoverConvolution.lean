import Langlands.Covering.KazhdanPatterson.KPTraceSpinLocalSmooth
import Langlands.Covering.KazhdanPatterson.KPTraceSpinPowers
import Langlands.Analysis.CompactLinearParameterIntegralProof

/-! # Local smoothness under convolution on real covers -/

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open Filter _root_.Topology _root_.MeasureTheory _root_.MeasureTheory.Measure
open Langlands.Analysis Set
open scoped Matrix.Norms.Operator ContDiff CompactlySupported

variable {G : Type} [Group G] [TopologicalSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] {m : ℕ}
local notation "M" => Matrix (Fin m) (Fin m) ℝ
local notation "GL" => Langlands.GeneralLinear m ℝ

private theorem compact_measurable_induction {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] {K : Set Y} (hk : IsCompact K) (P : Set Y → Prop)
    (he : P ∅) (hu : ∀ s t, MeasurableSet s → MeasurableSet t → Disjoint s t → P s → P t → P (s ∪ t))
    (hl : ∀ y ∈ K, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ ∀ s ⊆ U, MeasurableSet s → P s) : P K := by
  let Q := fun k : Set Y => ∃ U : Set Y, IsOpen U ∧ k ⊆ U ∧ ∀ s ⊆ U, MeasurableSet s → P s
  suffices h : Q K by
    obtain ⟨U,_,hU,hP⟩ := h
    exact hP _ hU hk.measurableSet
  refine hk.induction_on ⟨∅,isOpen_empty,Subset.rfl,fun s hs _ => ?_⟩ ?_ ?_ ?_
  · rwa [subset_empty_iff.mp hs]
  · rintro s t hst ⟨U,ho,ht,hU⟩
    exact ⟨U,ho,hst.trans ht,hU⟩
  · rintro s t ⟨U,ho,hs,hU⟩ ⟨V,hv,ht,hV⟩
    refine ⟨U ∪ V,ho.union hv,union_subset_union hs ht,?_⟩
    intro A ha hm
    have h₁ := hm.inter ho.measurableSet
    have h₂ := hm.diff ho.measurableSet
    have h := hu (A ∩ U) (A \ U) h₁ h₂ (by exact Set.disjoint_left.mpr fun _ h h' => h'.2 h.2)
      (hU _ inter_subset_right h₁) (hV _ (fun x hx => (ha hx.1).resolve_left hx.2) h₂)
    rwa [show A ∩ U ∪ A \ U = A by ext x; simp] at h
  · intro y hy
    obtain ⟨U,ho,hyU,hU⟩ := hl y hy
    exact ⟨U,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hyU),U,ho,Subset.rfl,hU⟩

/-- Near `x` the set integral for convolution has a smooth matrix formula. -/
def SmoothCoverIntegralAt (p : G →* GL) (μ : Measure G) (f g : G → ℂ) (x : G) (s : Set G) : Prop :=
  ∃ F : M → ℂ, ContDiff ℝ ∞ F ∧
    ∀ᶠ z in 𝓝 x, (∫ y in s, f y * g (y⁻¹ * z) ∂μ) = F (p z).val

variable [IsTopologicalGroup G] {p : G →* Langlands.GeneralLinear m ℝ}
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

private theorem SmoothOnRealCover.integral (hp : Continuous p) (f g : C_c(G, ℂ))
    (h : SmoothOnRealCover p g) (x : G) : SmoothCoverIntegralAt p μ f g x (tsupport f) := by
  have hi (z : G) : Integrable (fun y => f y * g (y⁻¹ * z)) μ :=
    (f.continuous.mul (g.continuous.comp (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
      (f.hasCompactSupport.mul_right)
  apply compact_measurable_induction f.hasCompactSupport.isCompact
  · exact ⟨fun _ => 0, contDiff_const, Eventually.of_forall fun _ => by simp⟩
  · rintro s t _ ht hst ⟨F,hF,hf⟩ ⟨H,hH,hh⟩
    refine ⟨fun z => F z + H z,hF.add hH,?_⟩
    filter_upwards [hf, hh] with z hz hz'
    rw [setIntegral_union hst ht (hi z).integrableOn (hi z).integrableOn, hz, hz']
  intro y _
  obtain ⟨F,hF,he⟩ := h (y⁻¹ * x)
  have hc : ContinuousAt (fun w : G × G => w.1⁻¹ * w.2) (y,x) :=
    (continuous_fst.inv.mul continuous_snd).continuousAt
  have hxy : ∀ᶠ w : G × G in 𝓝 (y,x), g (w.1⁻¹ * w.2) = F (p (w.1⁻¹ * w.2)).val :=
    hc.eventually (p := fun t => g t = F (p t).val) he
  obtain ⟨U,V,ho,hy,hv,hx,hUV⟩ := mem_nhds_prod_iff'.mp hxy
  refine ⟨U,ho,hy,?_⟩
  intro s hs hm
  let A : G → M →L[ℝ] M := fun a => ContinuousLinearMap.mul ℝ M (p a⁻¹).val
  have hA : Continuous A := (ContinuousLinearMap.mul ℝ M).continuous.comp
    (Units.continuous_val.comp (hp.comp continuous_inv))
  have hd := (compactLinearParameterIntegral G M M (μ.restrict s) (tsupport f)
    f.hasCompactSupport.isCompact univ isOpen_univ univ isOpen_univ f f.continuous A hA F
    hF.contDiffOn (fun _ _ _ _ => mem_univ _)).1
  refine ⟨_,contDiffOn_univ.mp hd,?_⟩
  filter_upwards [hv.mem_nhds hx] with z hz
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport f)]
  · apply setIntegral_congr_fun hm
    intro a ha
    have he' : g (a⁻¹ * z) = F (p (a⁻¹ * z)).val := hUV (show (a,z) ∈ U ×ˢ V from ⟨hs ha,hz⟩)
    dsimp only
    rw [he',map_mul]
    rfl
  · intro a ha
    rw [image_eq_zero_of_notMem_tsupport ha, zero_mul]

variable [LocallyCompactSpace G] [SecondCountableTopology G]

theorem SmoothOnRealCover.convolution (hp : Continuous p) (f g : C_c(G, ℂ))
    (h : SmoothOnRealCover p g) : SmoothOnRealCover p (compactlySupportedMulConvolution μ f g) := by
  intro x
  obtain ⟨F,hF,he⟩ := h.integral μ hp f g x
  refine ⟨F,hF,?_⟩
  filter_upwards [he] with z hz
  rw [compactlySupportedMulConvolution_apply, ← hz, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro y hy
  rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]

theorem SmoothOnRealCover.powers (hp : Continuous p) {f : C_c(G, ℂ)}
    (h : SmoothOnRealCover p f) (j : ℕ) :
    SmoothOnRealCover p (compactlySupportedMulConvolutionPowers μ f j) := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih.convolution μ hp f _

theorem RealSpinCover.smoothOnRealCover_spinPower (C : RealSpinCover m G)
    (μ : Measure G) [μ.IsHaarMeasure] (a R : ℝ) (j : ℕ) :
    SmoothOnRealCover C.proj (C.spinPower μ a R j) := by
  intro x
  obtain ⟨F,hF,he⟩ := (C.smoothOnRealCover_test R).powers μ C.continuous_proj j x
  exact ⟨fun A => (a : ℂ)^j * F A, contDiff_const.mul hF,
    he.mono fun _ hy => congrArg (fun z => (a : ℂ)^j * z) hy⟩

end Langlands.KazhdanPatterson
