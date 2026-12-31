import Langlands.Stabilization.Local.CompactExtensionProof
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.Urysohn

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ComplexConjugate ComplexInnerProductSpace Classical
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.HarmonicAnalysis.CompactCharacterCompleteness

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
local notation "D" => PontryaginDual G
local notation "T" => (ContinuousMap.toLp 2 μ ℂ : C(G, ℂ) →L[ℂ] Lp ℂ 2 μ)

theorem countable_compactDual (G : Type) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [SecondCountableTopology G] :
    Countable (PontryaginDual G) := by
  apply TopologicalSpace.separableSpace_iff_countable.mp
  have : SecondCountableTopology (PontryaginDual G) :=
    (ContinuousMonoidHom.isEmbedding_toContinuousMap G Circle).secondCountableTopology
  infer_instance

/-- Fourier coefficient on the compact factor of a split torus quotient. -/
def splitCompactCoeff (f : G → ℂ) (χ : D) := ∫ x, f x * conj (χ x : ℂ) ∂μ

omit [CommGroup G] [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [μ.IsHaarMeasure] in
private theorem compact_inner (f g : C(G,ℂ)) :
    ⟪T f, T g⟫ = ∫ x, g x * conj (f x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ g]
    with x hx hy
  rw [hx,hy,RCLike.inner_apply]

omit [T2Space G] [SecondCountableTopology G] in
private theorem compact_orthonormal : Orthonormal ℂ (fun χ : D => T (complexMap χ)) := by
  rw [orthonormal_iff_ite]
  intro χ η
  rw [compact_inner]
  have he (x : G) : complexMap η x * conj (complexMap χ x) = ((η * χ⁻¹) x : ℂ) := by
    rw [← complexMap_apply,complexMap_mul,complexMap_inv]
    rfl
  simp only [he]
  split_ifs with h
  · subst η
    simp
  · exact integral_eq_zero μ _ (fun e => h (mul_inv_eq_one.mp e).symm)

private theorem compact_span :
    ⊤ ≤ (Submodule.span ℂ (Set.range (fun χ : D => T (complexMap χ)))).topologicalClosure := by
  have hs := span_topologicalClosure_eq_top (⊤ : Subgroup D) (by
    intro x y h
    obtain ⟨χ,hχ⟩ := Langlands.Stabilization.Local.CompactExtension.separates (x / y)
      (div_ne_one.mpr h)
    exact ⟨⟨χ,Subgroup.mem_top _⟩,fun e => hχ (by rw [map_div]; exact div_eq_one.mpr e)⟩)
  have hd : DenseRange (T) := ContinuousMap.toLp_denseRange ℂ μ ℂ (by norm_num)
  have hm := hd.topologicalClosure_map_submodule hs
  rw [Submodule.map_span] at hm
  refine hm.ge.trans (Submodule.topologicalClosure_mono (Submodule.span_mono ?_))
  rintro _ ⟨_,⟨χ,rfl⟩,rfl⟩
  exact ⟨χ.val,rfl⟩

/-- The compact factor has no residual part orthogonal to the circle characters. -/
theorem hasSum_splitCompactCoeff {f g : G → ℂ} (hf : Continuous f) (hg : Continuous g) :
    HasSum (fun χ : D => splitCompactCoeff μ f χ * conj (splitCompactCoeff μ g χ))
      (∫ x, f x * conj (g x) ∂μ) := by
  let u : C(G,ℂ) := ⟨f,hf⟩
  let v : C(G,ℂ) := ⟨g,hg⟩
  have h := (HilbertBasis.mk (compact_orthonormal μ) (compact_span μ)).hasSum_inner_mul_inner (T v) (T u)
  rw [HilbertBasis.coe_mk,compact_inner] at h
  refine h.congr_fun fun χ => ?_
  rw [← inner_conj_symm,compact_inner,compact_inner,mul_comm]
  rfl

/-- The squared coefficients sum to the squared `L²` norm. -/
theorem hasSum_sq_splitCompactCoeff {f : G → ℂ} (hf : Continuous f) :
    HasSum (fun χ : D => ‖splitCompactCoeff μ f χ‖ ^ 2) (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have h := hasSum_splitCompactCoeff μ hf hf
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,integral_complex_ofReal] at h
  exact Complex.hasSum_ofReal.mp h

omit [T2Space G] [SecondCountableTopology G] [CompactSpace G] [IsProbabilityMeasure μ] in
/-- Translation by multiplication on the argument gives the character itself. -/
theorem splitCompactCoeff_translate (f : G → ℂ) (χ : D) (a : G) :
    splitCompactCoeff μ (fun x => f (a * x)) χ = (χ a : ℂ) * splitCompactCoeff μ f χ := by
  unfold splitCompactCoeff
  conv_rhs => rw [← integral_mul_left_eq_self _ a, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_mul,Circle.coe_mul,map_mul,← Circle.coe_inv_eq_conj (χ a)]
  have ha : (χ a : ℂ) * ((χ a)⁻¹ : Circle) = 1 := by rw [← Circle.coe_mul,mul_inv_cancel,Circle.coe_one]
  linear_combination -f (a*x) * conj (χ x : ℂ) * ha

end Langlands.KazhdanPatterson.RankTwoMoments
