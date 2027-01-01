import Langlands.Covering.KazhdanPatterson.KPArchCorrelation
import Langlands.TraceFormula.ArchimedeanTensorTraceDetection

/-! # Positive trace approximation on finite sums of archimedean tensors -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 360000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global ArchimedeanGL
open Langlands.TraceFormula Langlands.TraceFormula.ArchimedeanUnitary
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped Classical CompactlySupported _root_.Topology

variable {K : Type} [Field K] [NumberField K] {n : ℕ}
local notation "I∞" => NumberField.InfinitePlace K
local notation "G" => InfiniteAdelicGL K n
local notation "D" => fun v : I∞ => GeneralLinear n (NumberField.InfinitePlace.Completion v)
local notation "e" => infiniteAdelicGLCoordinates K n
local notation "Test" => SmoothCompactKernel K n

/-- A smooth kernel with a product expression in the completion coordinates. -/
def KPArchPureKernel (g : Test) : Prop :=
  ∃ b : ∀ v : I∞, C_c((D) v, ℂ), ∀ x, g.val.val x = archimedeanTensorTest K n b x

/-- Finite linear combinations of pure smooth kernels. -/
def kpArchTensorSpace (K : Type) [Field K] [NumberField K] (n : ℕ) :
    Submodule ℂ (SmoothCompactKernel K n) := Submodule.span ℂ {g | KPArchPureKernel g}

theorem KPArchPureKernel.leftTranslate_mem {g : Test} (hg : KPArchPureKernel g) (a : G) :
    KPArchPureKernel (leftTranslate a g) := by
  obtain ⟨b,hb⟩ := hg
  let t (v : I∞) := Homeomorph.mulLeft ((e) a v)⁻¹
  refine ⟨fun v => ⟨⟨b v ∘ t v, (b v).continuous.comp (t v).continuous⟩,
    (b v).hasCompactSupport.comp_homeomorph (t v)⟩,fun x => ?_⟩
  rw [leftTranslate_apply, hb]
  change (∏ v, b v ((e) (a⁻¹ * x) v)) = ∏ v, b v (((e) a v)⁻¹ * (e) x v)
  rw [map_mul, map_inv]
  rfl

theorem kpArchTensorSpace.leftTranslate_mem {g : Test} (hg : g ∈ kpArchTensorSpace K n) (a : G) :
    leftTranslate a g ∈ kpArchTensorSpace K n := by
  unfold kpArchTensorSpace at *
  induction hg using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (KPArchPureKernel.leftTranslate_mem hx a)
  | zero =>
    have h : leftTranslate a (0 : Test) = 0 := by
      apply Subtype.ext; apply Subtype.ext; funext x; rw [leftTranslate_apply]; rfl
    rw [h]; exact Submodule.zero_mem _
  | add g k _ _ hg hk =>
    have h : leftTranslate a (g+k) = leftTranslate a g + leftTranslate a k := by
      apply Subtype.ext; apply Subtype.ext; funext x
      change _ = (leftTranslate a g).val.val x + (leftTranslate a k).val.val x
      simp only [leftTranslate_apply]; rfl
    rw [h]; exact Submodule.add_mem _ hg hk
  | smul c g _ hg =>
    have h : leftTranslate a (c • g) = c • leftTranslate a g := by
      apply Subtype.ext; apply Subtype.ext; funext x
      change _ = c • (leftTranslate a g).val.val x
      simp only [leftTranslate_apply]; rfl
    rw [h]; exact Submodule.smul_mem _ c hg

private local instance (v : I∞) : MeasurableSpace ((D) v) := borel _
private local instance (v : I∞) : BorelSpace ((D) v) := ⟨rfl⟩
private local instance (v : I∞) : LocallyCompactSpace ((D) v) := by
  let : LocallyCompactSpace (Matrix (Fin n) (Fin n) v.Completion) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → v.Completion))
  infer_instance
private local instance (v : I∞) : SecondCountableTopology ((D) v) := by
  let : SecondCountableTopology v.Completion := infiniteCompletion_secondCountableTopology K v
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) v.Completion) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → v.Completion))
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) v.Completion)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isInducing_embedProduct.secondCountableTopology
private local instance : SecondCountableTopology G := infiniteGL_secondCountableTopology K n
private local instance : MeasurableSpace G := ArchimedeanGL.borelMeasurableSpace K n
private local instance : BorelSpace G := ArchimedeanGL.borelMeasurableSpace_borelSpace K n

section Product
variable (μ : ∀ v : NumberField.InfinitePlace K, Measure (GeneralLinear n v.Completion))
    [∀ v, (μ v).IsHaarMeasure]
local notation "pμ" => infiniteAdelicProductHaar K n μ

/-- Integration in the completion coordinates for a separable integrand. -/
theorem kpArchTensorIntegral (f : ∀ v : I∞, (D) v → ℂ) :
    (∫ x : G, ∏ v, f v ((e) x v) ∂pμ) = ∏ v, ∫ z, f v z ∂μ v := by
  change (∫ x : G, ∏ v, f v ((e) x v)
    ∂Measure.map (e).symm.toHomeomorph.toMeasurableEquiv (Measure.pi μ)) = _
  rw [integral_map_equiv]
  change (∫ x : (∀ v, (D) v), ∏ v, f v ((e) ((e).symm x) v) ∂Measure.pi μ) = _
  simp only [(e).apply_symm_apply]
  exact integral_fintype_prod_eq_prod f

/-- Pure smooth test of integral and absolute integral one for the product Haar measure. -/
theorem exists_kpArchPureKernel (U : Set G) (hU : U ∈ 𝓝 (1 : G)) :
    ∃ g : Test, KPArchPureKernel g ∧ Function.support g.val.val ⊆ U ∧
      (∫ x, g.val.val x ∂pμ) = 1 ∧ (∫ x, ‖g.val.val x‖ ∂pμ) = 1 := by
  have hU' : (e).symm ⁻¹' U ∈ 𝓝 (1 : ∀ v, (D) v) := by
    apply (e).symm.continuous.continuousAt.preimage_mem_nhds
    change U ∈ 𝓝 ((e).symm 1)
    rwa [map_one]
  rw [nhds_pi, Filter.mem_pi] at hU'
  obtain ⟨s, -, V, hV, hsub⟩ := hU'
  choose b hb hs hm hn using fun v => exists_normalizedInfiniteLocalTest v n (μ v) (V v) (hV v)
  let g : Test := archimedeanSmoothTensor b hb
  refine ⟨g,⟨b,fun _ => rfl⟩,?_,?_,?_⟩
  · intro x hx
    have hp : (e) x ∈ s.pi V := fun v _ =>
      hs v (subset_tsupport (b v) (fun hz => hx (Finset.prod_eq_zero (Finset.mem_univ v) hz)))
    simpa only [Set.mem_preimage, (e).symm_apply_apply] using hsub hp
  · change (∫ x : G, ∏ v, b v ((e) x v) ∂pμ) = 1
    rw [kpArchTensorIntegral μ (fun v => b v)]
    simp only [hm, Finset.prod_const_one]
  · change (∫ x : G, ‖∏ v, b v ((e) x v)‖
      ∂Measure.map (e).symm.toHomeomorph.toMeasurableEquiv (Measure.pi μ)) = 1
    rw [integral_map_equiv]
    change (∫ x : (∀ v, (D) v), ‖∏ v, b v ((e) ((e).symm x) v)‖ ∂Measure.pi μ) = 1
    simp only [(e).apply_symm_apply, norm_prod]
    rw [integral_fintype_prod_eq_prod (μ := μ) (fun v (z : (D) v) => ‖b v z‖)]
    simp only [hn, Finset.prod_const_one]
end Product

/-- A pure tensor acts nontrivially on any specified nonzero vector. -/
theorem exists_kpArchPureKernel_ne_zero (m : Measure G) [m.IsHaarMeasure]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {π : G →* (E →L[ℂ] E)} {A : Test → E →L[ℂ] E} (hπ : IsUnitaryRepresentation π)
    (hA : ∀ g, IsIntegratedOperator m π g (A g)) {x : E} (hx : x ≠ 0) :
    ∃ g : Test, KPArchPureKernel g ∧ A g x ≠ 0 := by
  let μ (v : I∞) : Measure ((D) v) := Measure.haar
  have : ∀ v, (μ v).IsHaarMeasure := fun _ => by unfold μ; infer_instance
  let p := infiniteAdelicProductHaar K n μ
  have : p.IsHaarMeasure := isHaarMeasure_infiniteAdelicProductHaar K n μ
  have hc : Continuous (fun g : G => π g x) :=
    (show Continuous (fun y : G × E => π y.1 y.2) from hπ.1).comp (continuous_id.prodMk continuous_const)
  let U := {g : G | ‖π g x - x‖ < ‖x‖ / 2}
  have hU : U ∈ 𝓝 (1 : G) := by
    apply (isOpen_lt (hc.sub continuous_const).norm continuous_const).mem_nhds
    change ‖π 1 x - x‖ < ‖x‖ / 2
    simpa using half_pos (norm_pos_iff.mpr hx)
  obtain ⟨g,hg,hu,hi,hn⟩ := exists_kpArchPureKernel μ U hU
  refine ⟨g,hg,?_⟩
  have hcont := ArchimedeanGL.continuous K n g.val
  have hne : (∫ a, g.val.val a • π a x ∂p) ≠ 0 :=
    NormalizedAverage.integral_smul_ne_zero g.val.val (fun a => π a x) x hx
      ((hcont.smul hc).integrable_of_hasCompactSupport g.property.smul_right)
      (hcont.integrable_of_hasCompactSupport g.property) hi hn (fun _ ha => le_of_lt (hu ha))
  rw [hA g x, Measure.isMulLeftInvariant_eq_smul m p, integral_smul_nnreal_measure, NNReal.smul_def]
  exact smul_ne_zero (NNReal.coe_ne_zero.mpr (Measure.haarScalarFactor_pos_of_isHaarMeasure m p).ne') hne

section Successor
variable {r : ℕ}
local notation "Gr" => InfiniteAdelicGL K (r+1)
local notation "Tr" => SmoothCompactKernel K (r+1)
local notation "T₀" => kpArchTensorSpace K (r+1)
local notation "m₀" => leftHaarMeasure K (r+1)

private theorem squareSystem_of_family {I : Type} {χ : I → Tr → ℂ}
    (H : I → Type) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] (σ : ∀ i, Gr →* (H i →L[ℂ] H i))
    (Z : ∀ i, Tr → (H i →L[ℂ] H i)) (hσ : ∀ i, IsIrreducibleUnitaryRepresentation (σ i))
    (hz : ∀ i g, IsIntegratedOperator m₀ (σ i) g (Z i g)) (he : ∀ i g, operatorTrace (Z i g) = χ i g) :
    IsKPSquareSystem (fun i (g : ↥T₀) => χ i (correlation m₀ g)) := by
  let : AddCommGroup ↥T₀ := Module.addCommMonoidToAddCommGroup ℂ
  let A (i : I) := (integratedLinearMap m₀ (hσ i).1 (hz i)).comp (T₀).subtype
  have hcorr (i : I) (g : ↥T₀) : Z i (correlation m₀ g) = (A i g).adjoint.comp (A i g) :=
    integrated_correlation m₀ (hσ i).1 (hz i) g
  simp_rw [← he, hcorr]
  have hf : IsKPSquareOperatorFamily (T := ↥T₀) σ A := by
    refine ⟨fun i => (hσ i).1.2, fun i => (hσ i).2, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have := (hσ i).2.1
      obtain ⟨x,hx⟩ := exists_ne (0 : H i)
      obtain ⟨g,hp,hg⟩ := exists_kpArchPureKernel_ne_zero m₀ (hσ i).1 (hz i) hx
      change A i ⟨g,Submodule.subset_span hp⟩ x ≠ 0 at hg
      rw [hi] at hg
      exact hg rfl
    · intro y g
      exact ⟨⟨leftTranslate y g, kpArchTensorSpace.leftTranslate_mem g.property y⟩, fun i => ContinuousLinearMap.ext
        (integrated_leftTranslate m₀ (hσ i).1 (hz i) y g)⟩
    · intro i j B hB g
      exact ContinuousLinearMap.ext (map_integrated_apply m₀ (hσ i).1 (hz i) (hz j) B hB g)
    · intro i g
      rw [← hcorr]
      obtain ⟨T,hT,ht⟩ := archimedeanUnitaryTraceClass K (r+1) m₀ (H i) (σ i) (hσ i) (correlation m₀ g)
      have heq : Z i (correlation m₀ g) = T := ContinuousLinearMap.ext fun x =>
        (hz i _ x).trans (hT x).symm
      rwa [heq]
  exact hf.squareSystem

/-- Correlations of finite tensor sums give a square system of irreducible traces. -/
theorem KPRealizedArchTrace.tensor_squareSystem {I : Type} {χ : I → Tr → ℂ}
    (hχ : ∀ i, KPRealizedArchTrace (χ i)) :
    IsKPSquareSystem (fun i (g : ↥T₀) => χ i (correlation m₀ g)) := by
  unfold KPRealizedArchTrace at hχ
  choose H a b c σ Z h using hχ
  exact squareSystem_of_family H σ Z (fun i => (h i).1) (fun i => (h i).2.1) (fun i => (h i).2.2)

/-- Simultaneous approximation by positive tests built from the tensor space. -/
theorem KPNormalizedArchTrace.tensor_approximate {φ : Tr → ℂ} (hφ : KPNormalizedArchTrace φ)
    {I : Type} {χ : I → Tr → ℂ} (hχ : ∀ i, KPRealizedArchTrace (χ i)) :
    ((1 : I → ℂ), (1 : ℂ)) ∈ closure {z : (I → ℂ) × ℂ | ∃ g : ↥T₀,
      (∀ i, 0 ≤ (z.1 i).re) ∧ (∀ i, χ i (correlation m₀ g) = z.1 i) ∧
      φ (correlation m₀ g) = z.2} := by
  obtain ⟨J,hJ,η,b,hη,hb,hφ⟩ := hφ
  let _ := hJ
  let f : I ⊕ J → Tr → ℂ := Sum.elim χ η
  have hf : ∀ k, KPRealizedArchTrace (f k) := fun k => Sum.rec hχ hη k
  have hq := KPRealizedArchTrace.tensor_squareSystem hf
  let L : (I ⊕ J → ℂ) → (I → ℂ) × ℂ :=
    fun v => (fun i => v (.inl i), ∑ j, b j * v (.inr j))
  have hL : Continuous L := by unfold L; fun_prop
  have h1 : L 1 = (1,1) := Prod.ext rfl (by simp [L, hb])
  refine closure_mono ?_ (image_closure_subset_closure_image hL ⟨1,hq.one_mem_closure,h1⟩)
  rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
  exact ⟨g,fun i => hq.nonneg (.inl i) g, fun _ => rfl,hφ _⟩

end Successor
end Langlands.KazhdanPatterson
