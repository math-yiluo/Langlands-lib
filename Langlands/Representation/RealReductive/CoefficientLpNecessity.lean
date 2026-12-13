import Langlands.Analysis.ExponentialPolynomialFiberVanishing
import Langlands.Representation.RealReductive.CoefficientRayDecay
import Langlands.Representation.RealReductive.StandardFaceCoefficientExpansion

/-! # Strict exponent inequalities from integrability -/

noncomputable section

set_option autoImplicit false

open Polynomial Filter MeasureTheory Langlands.Analysis
open scoped Topology

namespace Langlands.RealReductive.CoefficientExpansion

open private weightedAffineRayPolynomial natDegree_weightedAffineRayPolynomial_le
  exponents_of_weightedAffineRayPolynomial_ne_zero from
  Langlands.Representation.RealReductive.ChamberExpansionExponentComparison


universe u v x

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}
local notation "K" => R.maximalCompact × R.maximalCompact

/-- The neutral frequencies supplied by leading exponents after subtracting `m`
from their values in direction `H`. -/
def neutralRayFrequencies {X : Type x} (E : CoefficientExpansion P X)
    (H : P.splitPart) (m : ℝ) : Set ℂ :=
  (fun ν : P.ComplexDual => ν H - (m : ℂ)) '' {ν ∈ E.leadingExponents | (ν H).re = m}

private theorem closedRay_gap {X : Type x} (E : CoefficientExpansion P X)
    (hE : E.HasFiniteLeadingExponents) {H : P.splitPart} (hH : H ∈ P.closedPositiveChamber)
    {m : ℝ} (hm : ∀ ν ∈ E.leadingExponents, (ν H).re ≤ m) :
    ∃ δ > 0, ∀ ν ∈ E.exponents,
      ν H - (m : ℂ) ∈ E.neutralRayFrequencies H m ∨ (ν H).re - m ≤ -δ := by
  classical
  let A := (P.positiveRoots_finite.toFinset.filter fun α => 0 < α H).image fun α => α H
  let B := (hE.1.toFinset.filter fun ν => (ν H).re < m).image fun ν => m - (ν H).re
  let S := insert 1 (A ∪ B)
  have hS : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let δ := S.min' hS
  have hδ : 0 < δ := by
    apply (Finset.lt_min'_iff _ _).mpr
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact zero_lt_one
    rcases Finset.mem_union.mp hr with hr | hr
    · obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hr
      exact (Finset.mem_filter.mp hα).2
    · obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp hr
      exact sub_pos.mpr (Finset.mem_filter.mp hν).2
  have hshift (η : Module.Dual ℝ P.splitPart) (hη : η ∈ AddSubmonoid.closure P.positiveRoots) :
      η H = 0 ∨ δ ≤ η H := by
    induction hη using AddSubmonoid.closure_induction with
    | mem α hα =>
      rcases (hH α hα).eq_or_lt with he | hp
      · exact Or.inl he.symm
      have hmem : α H ∈ A := Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨P.positiveRoots_finite.mem_toFinset.mpr hα, hp⟩)
      exact Or.inr (Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_union_left B hmem)))
    | zero => exact Or.inl rfl
    | add α β _ _ ha hb =>
      rw [LinearMap.add_apply]
      rcases ha with ha | ha
      · simpa only [ha, zero_add] using hb
      right
      rcases hb with hb | hb <;> linarith
  refine ⟨δ, hδ, fun ν hν => ?_⟩
  obtain ⟨μ, hμ, η, hη, rfl⟩ := hE.2 ν hν
  change μ H - (η H : ℂ) - (m : ℂ) ∈ _ ∨ (μ H - (η H : ℂ)).re - m ≤ -δ
  rcases hshift η hη with he | he
  · rw [he, Complex.ofReal_zero, sub_zero]
    rcases lt_or_eq_of_le (hm μ hμ) with hlt | heq
    · have hmem : m - (μ H).re ∈ B :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hE.1.mem_toFinset.mpr hμ, hlt⟩)
      have h := Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_union_right A hmem))
      exact Or.inr (by linarith)
    · exact Or.inl ⟨μ, ⟨hμ, heq⟩, rfl⟩
  · right
    rw [Complex.sub_re, Complex.ofReal_re]
    linarith [hm μ hμ]

private theorem shifted_closedRay_hasSum (E : CoefficientExpansion P K) {f : G → ℂ}
    (hE : E.IsChamberExpansion f) (a : K) {T H : P.splitPart}
    (hT : T ∈ P.openPositiveChamber) (hH : H ∈ P.closedPositiveChamber) (m : ℝ) :
    ∀ᶠ t : ℝ in atTop,
      HasSum (fun ν => (weightedAffineRayPolynomial E ν a T H).eval (t : ℂ) *
        Complex.exp ((ν H - (m : ℂ)) * (t : ℂ)))
        (Complex.exp ((P.rho (T + t • H) : ℂ) - (m : ℂ) * (t : ℂ)) *
          f ((a.1 : G) * (P.splitPartExp (T + t • H) : G) * (a.2 : G))) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hmem : T + t • H ∈ P.openPositiveChamber := by
    intro α hα
    rw [map_add, map_smul, smul_eq_mul]
    exact add_pos_of_pos_of_nonneg (hT α hα) (mul_nonneg ht (hH α hα))
  obtain ⟨-, hs⟩ := hE (T + t • H) hmem a
  let c := Complex.exp ((P.rho (T + t • H) : ℂ) - (m : ℂ) * (t : ℂ))
  have hterm (ν : P.ComplexDual) :
      c * E.term ν a (T + t • H) =
        (weightedAffineRayPolynomial E ν a T H).eval (t : ℂ) *
          Complex.exp ((ν H - (m : ℂ)) * (t : ℂ)) := by
    calc
      _ = E.coefficient ν a (T + t • H) *
          Complex.exp (ν (T + t • H) - (m : ℂ) * (t : ℂ)) := by
        rw [term, mul_left_comm, ← Complex.exp_add]
        congr 2
        ring
      _ = _ := by
        rw [weightedAffineRayPolynomial, eval_mul, eval_C, E.eval_affineRayPolynomial,
          mul_comm (Complex.exp (ν T)), mul_assoc, ← Complex.exp_add]
        congr 2
        rw [map_add, map_smul, Complex.real_smul]
        ring
  simp_rw [← hterm]
  exact hs.mul_left _

/-- The strict estimate holds also when infinitely many exponents agree on the ray. -/
theorem strict_leadingExponents_of_memLp {E : CoefficientExpansion P K} {f : G → ℂ}
    (hR : R.IsInnerType) (hP : P.IsMinimal) (hf : Continuous f)
    (hz : IsEnvelopingCenterFiniteFunction R f) (hK : IsKBifiniteFunction R f)
    (hE : E.IsChamberExpansion f) (hfin : E.HasFiniteLeadingExponents)
    (hχ : ∃ χ : R.splitComponent →* ℂˣ, Continuous χ ∧ (∀ a, ‖(χ a : ℂ)‖ = 1) ∧
      ∀ (a : R.splitComponent) (g : G), f ((a : G) * g) = (χ a : ℂ) * f g)
    {p : ℝ} (hp : 1 ≤ p) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (hm : MemLp (fun g : R.zeroGroup => f (g : G)) (ENNReal.ofReal p) μ) :
    ∀ ν ∈ E.leadingExponents, ∀ H ∈ P.closedPositiveChamber,
      (∃ α ∈ P.positiveRoots, 0 < α H) → (ν H).re < (1 - 2 / p) * P.rho H := by
  classical
  intro ν hν H hH hne
  by_contra! hle
  obtain ⟨ξ, hξ', hmax⟩ := Finset.exists_max_image hfin.1.toFinset (fun η => (η H).re)
    ⟨ν, hfin.1.mem_toFinset.mpr hν⟩
  have hξ := hfin.1.mem_toFinset.mp hξ'
  let m := (ξ H).re
  have htop (η : P.ComplexDual) (hη : η ∈ E.leadingExponents) : (η H).re ≤ m :=
    hmax η (hfin.1.mem_toFinset.mpr hη)
  have hlow := hle.trans (htop ν hν)
  let z (η : P.ComplexDual) := η H - (m : ℂ)
  obtain ⟨δ, hδ, hgap⟩ := closedRay_gap E hfin hH htop
  have hB : (E.neutralRayFrequencies H m).Finite :=
    (hfin.1.subset (fun _ h => h.1)).image _
  have hre : ∀ b ∈ E.neutralRayFrequencies H m, b.re = 0 := by
    rintro _ ⟨η, ⟨-, he⟩, rfl⟩
    simp [Complex.sub_re, he]
  refine E.not_mem_exponents_of_hasSum_zero hE hfin (z ⁻¹' {z ξ}) ?_ ξ rfl hξ.1
  intro T hT a
  let q (η : P.ComplexDual) := weightedAffineRayPolynomial E η a T H
  let g (t : ℝ) := Complex.exp ((P.rho (T + t • H) : ℂ) - (m : ℂ) * (t : ℂ)) *
    f ((a.1 : G) * (P.splitPartExp (T + t • H) : G) * (a.2 : G))
  have hg : Tendsto g atTop (𝓝 0) := by
    have hl := (ParabolicPair.tendsto_exp_mul_norm_coefficient μ hR hP hf hz hK hp hm hχ
      (ParabolicPair.rho_pos_of_noncentral_chamber hH hne) a.1 a.2 T).const_mul (Real.exp (P.rho T))
    rw [mul_zero] at hl
    refine squeeze_zero_norm' ?_ hl
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    unfold g
    rw [norm_mul, Complex.norm_exp, ← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero, map_add, map_smul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right hlow ht]
  have hq := hasSum_zero_of_neutral_exponentialFiber q z E.degreeBound g hB hre hδ
    (fun η hη hn => by
      have h := (hgap η (exponents_of_weightedAffineRayPolynomial_ne_zero E hη)).resolve_left hn
      simpa only [z, Complex.sub_re, Complex.ofReal_re] using h)
    (fun η => natDegree_weightedAffineRayPolynomial_le E η a T H)
    (shifted_closedRay_hasSum E hE a hT hH m) hg
    (show z ξ ∈ E.neutralRayFrequencies H m from ⟨ξ, ⟨hξ, rfl⟩, rfl⟩) 0
  have hs := hq.mul_right (Complex.exp (-(P.rho T : ℂ)))
  rw [zero_mul] at hs
  refine hs.congr_fun fun i => ?_
  have he := E.eval_affineRayPolynomial i.val a T H 0
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at he
  simp only [q, weightedAffineRayPolynomial, eval_mul, eval_C, he, term, sub_eq_add_neg,
    Complex.exp_add]
  ring

end Langlands.RealReductive.CoefficientExpansion
