import Langlands.Representation.RealReductive.EllipticConjugationChart
import Langlands.Representation.RealReductive.CompactCentralizerLengthStatement
import Langlands.Representation.RealReductive.CartanLengthMulComparison
import Langlands.Representation.RealReductive.CartanLengthGeometry

/-! # Weighted orbital bounds by averaging -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false

namespace Langlands.RealReductive.EllipticConjugation

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (H : RealReductiveGroup A G)

private def wt (s : ℝ) (x : G) := ENNReal.ofReal ((1 + H.cartanLength x) ^ (-s))

private theorem length_weight (hlen : CompactCentralizerLengthStatement H) (C : Set G)
    (hC : IsCompact C) (hc : ∀ y ∈ C, IsCompact (Subgroup.centralizer ({y} : Set G) : Set G))
    (s : ℝ) (hs : 0 ≤ s) (V : Set G) (hV : IsCompact V) :
    ∃ B : ℝ≥0, ∀ y ∈ C, ∀ v ∈ V, ∀ x : G,
      wt H s ((v * x)⁻¹ * y * (v * x)) ≤ B * wt H s x := by
  obtain ⟨b,hb,hb'⟩ := hlen C hC hc
  obtain ⟨L,hL,hL'⟩ := H.exists_one_add_cartanLength_le_mul_left
  obtain ⟨m,hm⟩ := (hV.image H.continuous_cartanLength_of_traceForm).bddAbove
  let D := L * ((1+b) * (1+|m|))
  have hD : 0 < D := by unfold D; positivity
  refine ⟨(D⁻¹ ^ (-s)).toNNReal, ?_⟩
  intro y hy v hv x
  let z := (v * x)⁻¹ * y * (v * x)
  have h₀ (g : G) : 0 < 1 + H.cartanLength g := by linarith [H.cartanLength_nonneg g]
  have h : D⁻¹ * (1 + H.cartanLength x) ≤ 1 + H.cartanLength z := by
    rw [inv_mul_le_iff₀ hD]
    apply (hL' x v).trans
    calc
      _ ≤ L * (((1+b) * (1+H.cartanLength z)) * (1+|m|)) := by
        apply mul_le_mul_of_nonneg_left _ hL.le
        apply mul_le_mul _ _ (h₀ v).le (mul_nonneg (by positivity) (h₀ z).le)
        · have hz : H.cartanLength (v * x) ≤ b * (1 + H.cartanLength z) := hb' y hy _
          linarith [H.cartanLength_nonneg z]
        · exact add_le_add_right ((hm (mem_image_of_mem _ hv)).trans (le_abs_self m)) _
      _ = _ := by unfold D; ring
  have hw := Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr hD) (h₀ x)) h (neg_nonpos.mpr hs)
  rw [Real.mul_rpow (by positivity) (h₀ x).le] at hw
  unfold wt
  rw [ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hw

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

set_option maxHeartbeats 800000 in
/-- The weighted orbital integral is bounded by an integral of compact averages
with the weight on the conjugator. -/
theorem orbital_bound (hlen : CompactCentralizerLengthStatement H) (C : Set G) (hC : IsCompact C)
    (hc : ∀ y ∈ C, IsCompact (Subgroup.centralizer ({y} : Set G) : Set G)) (s : ℝ) (hs : 0 ≤ s) :
    ∃ T : Set G, IsCompact T ∧ ∃ B : ℝ≥0, ∀ y ∈ C, ∀ w : G → ℝ≥0∞, Measurable w →
      (∀ g : G, ∀ k ∈ H.maximalCompact, w (g * k) = w g) →
      (∫⁻ x, w (x⁻¹ * y * x) * ENNReal.ofReal ((1 + H.cartanLength (x⁻¹ * y * x)) ^ (-s)) ∂μ) ≤
      (B : ℝ≥0∞) * ∫⁻ x, (∫⁻ g in T, w (x⁻¹ * g * x) ∂μ) *
        ENNReal.ofReal ((1 + H.cartanLength x) ^ (-s)) ∂μ := by
  let := H.t2Space
  let := H.secondCountableTopology
  let := H.locallyCompactSpace
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  let : MeasurableSpace H.lieAlgebra := borel H.lieAlgebra
  have : BorelSpace H.lieAlgebra := ⟨rfl⟩
  let ν : Measure H.lieAlgebra := Measure.addHaar
  obtain ⟨T,hT,U,hU,hu,B,hB⟩ := average_bound H μ ν C hC hc
  obtain ⟨D,hD⟩ := length_weight H hlen C hC hc s hs _ (hu.image H.continuous_exp)
  have hν : ν U ≠ 0 := (ν.measure_pos_of_mem_nhds hU).ne'
  have hν' : ν U ≠ ⊤ := hu.measure_lt_top.ne
  refine ⟨T,hT,((ν U)⁻¹).toNNReal * (B * D),?_⟩
  intro y hy w hw hk
  let f (x : G) := w (x⁻¹ * y * x) * wt H s (x⁻¹ * y * x)
  have hw' : Continuous (wt H s) := by
    unfold wt
    apply ENNReal.continuous_ofReal.comp
    exact (continuous_const.add H.continuous_cartanLength_of_traceForm).rpow_const
      (fun x => Or.inl (by change 1 + H.cartanLength x ≠ 0; linarith [H.cartanLength_nonneg x]))
  have hf : Measurable f := (hw.mul hw'.measurable).comp (by fun_prop : Measurable
    (fun x : G => x⁻¹ * y * x))
  have hm : Measurable (Function.uncurry (fun X x => f (H.exp X * x))) :=
    hf.comp ((H.continuous_exp.comp continuous_fst).mul continuous_snd).measurable
  have he : ν U * (∫⁻ x, f x ∂μ) = ∫⁻ x, ∫⁻ X in U, f (H.exp X * x) ∂ν ∂μ := by
    rw [← lintegral_lintegral_swap hm.aemeasurable]
    simp_rw [lintegral_mul_left_eq_self, setLIntegral_const, mul_comm (ν U)]
  rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hν), mul_assoc]
  refine le_trans (b := (ν U)⁻¹ * (ν U * (∫⁻ x, f x ∂μ))) ?_ ?_
  · rw [← mul_assoc, ENNReal.inv_mul_cancel hν hν', one_mul]
    exact le_rfl
  rw [he, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)]
  apply mul_le_mul_right
  apply lintegral_mono
  intro x
  let q (X : H.lieAlgebra) := (H.exp X * x)⁻¹ * y * (H.exp X * x)
  have hq : Measurable (fun X => w (q X)) := hw.comp (by
    unfold q
    have := H.continuous_exp
    fun_prop : Measurable q)
  calc
    _ ≤ ∫⁻ X in U, w (q X) * (D * wt H s x) ∂ν :=
      setLIntegral_mono' hu.measurableSet fun X hX =>
        mul_le_mul_right (hD y hy _ (mem_image_of_mem H.exp hX) x) _
    _ = (∫⁻ X in U, w (q X) ∂ν) * (D * wt H s x) := lintegral_mul_const _ hq
    _ ≤ (B * ∫⁻ g in T, w (x⁻¹ * g * x) ∂μ) * (D * wt H s x) :=
      mul_le_mul_left (hB y hy x w hw hk) _
    _ = _ := by unfold wt; ac_rfl

end Langlands.RealReductive.EllipticConjugation
