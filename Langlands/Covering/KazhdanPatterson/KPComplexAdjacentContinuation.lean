import Langlands.Covering.KazhdanPatterson.KPComplexAdjacentMWComparison
import Langlands.Analysis.Meromorphic.IdentityTheorem
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointReversalContinuation

/-! # Continuation of the comparison of complex adjacent normalizations -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Set
open Langlands.Analysis.Meromorphic
open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor
  Langlands.LocalFactor.Archimedean Langlands.NormalizedIntertwining
  Langlands.NormalizedIntertwining.Archimedean BlockShape
open Langlands.NormalizedIntertwining.Archimedean.ComplexAdjacent (SingletonSwapPresentation)
open scoped _root_.Topology NNReal

local notation "ΓD" => gammaComplex.denominator

/-- The sign and standard Tate epsilon that relate the two choices of
complex adjacent intertwining integral. -/
def kpComplexAdjacentScale (a b : ComplexCharacterData) : ℂ :=
  (-1 : ℂ) ^ a.weight * Complex.I ^ (a.weight - b.weight).natAbs

private theorem gammaComplex_denominator_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    ΓD z ≠ 0 := by
  intro hp
  obtain ⟨m, hm⟩ := (gammaComplex_isPole z).mp hp
  rw [hm, Complex.neg_re, Complex.natCast_re] at hz
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- The simple Gamma normalization on the source strip is the meromorphic
singleton-block normalization with the degree and the standard additive
character scale. The identity clears the denominator of the presentation. -/
def KPComplexAdjacentContinuationStatement : Prop :=
  ∀ (n m : ℕ), 0 < n →
  ∀ {i j : Fin (m + 1)}, j.val = i.val + 1 →
  ∀ (π : Blocks ℂ (singletons (m + 1))), (∀ u, (π u).IsIrreducibleAdmissible) →
  ∀ (d : Fin (m + 1) → ComplexCharacterData),
    IsBlockParameters complexParameterSystem π (fun u => [d u]) →
  ∀ (P : SingletonSwapPresentation i j π),
    IsNormalizedPresentation complexParameterSystem 1 (Equiv.swap i j) π P →
  ∀ (f₀ : inducedKFinite π 0),
    let f := fun s => changeExponents (singletons (m + 1)) π 0 s f₀
    (∀ s, (f s).val ∈ principalSeries ℂ (m + 1)
      (kpComplexCharacterFamily (fun u => (d u).weight) (fun u => s u + (d u).exponent))) →
  ∀ (g : GeneralLinear (m + 1) ℂ) (H : (Fin (m + 1) → ℂ) → ℂ),
    let χ := (d i).mul (d j).inverse
    let z := fun s : Fin (m + 1) → ℂ => s i - s j + χ.exponent
    let t := fun s => z s + (χ.weight.natAbs : ℂ) / 2
    let S := {s | -(1 : ℝ) / n < (z s).re}
    DifferentiableOn ℂ H S →
    (∀ s, 0 < (z s).re →
      ΓD (1 + n * t s) * H s = ΓD (n * t s) *
        kpComplexIntertwiningIntegral (Equiv.swap i j) (f s).val g) →
    ∀ s ∈ S, P.den s * (kpComplexAdjacentScale (d i) (d j) * H s) =
      (n : ℂ) * ((P.num s).val (f s)).val g

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem kpComplexAdjacentContinuation : KPComplexAdjacentContinuationStatement := by
  intro n m hn i j hij π hπ d hd P hP f₀ f hf g H χ z t S hH hval
  let w := Equiv.swap i j
  let α := kpComplexAdjacentScale (d i) (d j)
  have hα : α ≠ 0 := mul_ne_zero (zpow_ne_zero _ (by norm_num))
    (pow_ne_zero _ Complex.I_ne_zero)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hneg : -(1 : ℝ) / n < 0 := div_neg_of_neg_of_pos (by norm_num) hnR
  have hz : Continuous z := by dsimp [z]; fun_prop
  have hS : IsOpen S := isOpen_lt continuous_const (Complex.continuous_re.comp hz)
  let ev (k : Fin (m + 1)) : (Fin (m + 1) → ℂ) →ₗ[ℝ] ℂ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℂ) k
  let L := Complex.reCLM.toLinearMap.comp (ev i - ev j)
  have hS_eq : S = {s | -(1 : ℝ) / n - χ.exponent.re < L s} := by
    ext s
    change -(1 : ℝ) / n < (s i - s j + χ.exponent).re ↔
      -(1 : ℝ) / n - χ.exponent.re < (s i - s j).re
    rw [Complex.add_re]
    constructor <;> intro hs <;> linarith
  have hSc : Convex ℝ S := hS_eq ▸ convex_halfSpace_gt L.isLinear _
  obtain ⟨B, hB⟩ := kpComplexAdjacentMWComparison m hij 1 π hπ d hd P hP
  let U := {s : Fin (m + 1) → ℂ | B < (s i - s j).re ∧ 0 < (z s).re}
  have hU : IsOpen U := (isOpen_lt continuous_const (Complex.continuous_re.comp
    ((continuous_apply i).sub (continuous_apply j)))).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp hz))
  have hi : j ≠ i := by intro h; subst j; omega
  let c : ℝ := max B (-χ.exponent.re) + 1
  have hUne : U.Nonempty := by
    let v : Fin (m + 1) → ℂ := Function.update (fun _ => 0) i (c : ℂ)
    refine ⟨v, ?_⟩
    have hcB : B < c := (le_max_left _ _).trans_lt (lt_add_one _)
    have hcχ : -χ.exponent.re < c := (le_max_right _ _).trans_lt (lt_add_one _)
    change B < (v i - v j).re ∧ 0 < (v i - v j + χ.exponent).re
    simp only [v, Function.update_self, Function.update_of_ne hi, sub_zero,
      Complex.add_re, Complex.ofReal_re]
    exact ⟨hcB, by linarith⟩
  obtain ⟨s₀, hs₀P, hs₀⟩ :=
    (dense_ne_zero_of_differentiable P.den_differentiable P.den_ne_zero).exists_mem_open hU hUne
  have hUs : ∀ s ∈ U, s ∈ S := fun _ hs => hneg.trans hs.2
  have hp : Differentiable ℂ (permutedParameter (B := singletons (m + 1)) w) :=
    differentiable_pi.2 fun u => differentiable_apply (w⁻¹ u)
  have hnum := P.differentiable_num_eval_changeExponents hp 0 f₀ g
  have hlocal : ∀ᶠ s in 𝓝 s₀, P.den s * (α * H s) =
      (n : ℂ) * ((P.num s).val (f s)).val g := by
    filter_upwards [hU.mem_nhds hs₀, P.den_differentiable.continuous.continuousAt.eventually_ne
      hs₀P] with s hs hPs
    let J := kpComplexIntertwiningIntegral w (f s).val g
    let M := ((P.value s).val (f s)).val g
    have hMW := hB s hs.1 hPs (f s) (hf s) g
    have hMW' : ΓD (1 + t s) * M = α * ΓD (t s) * J := by
      have hε : (χ.epsilon 1 ‖(1 : ℂ)‖₊ (nnnorm_pos.mpr (one_ne_zero : (1 : ℂ) ≠ 0))
          (s i - s j) : ℂ) = Complex.I ^ χ.weight.natAbs := by
        simp
      dsimp only at hMW
      change ΓD (1 + t s) * M =
        ((‖(1 : ℂ)‖ : ℂ) * (-1 : ℂ) ^ (d i).weight *
          (χ.epsilon 1 ‖(1 : ℂ)‖₊ (nnnorm_pos.mpr (one_ne_zero : (1 : ℂ) ≠ 0))
            (s i - s j) : ℂ)) * (ΓD (t s) * J) at hMW
      rw [hε, norm_one, Complex.ofReal_one, one_mul] at hMW
      change ΓD (1 + t s) * M = α * (ΓD (t s) * J) at hMW
      exact hMW.trans (mul_assoc _ _ _).symm
    have ht : 0 < (t s).re := by
      change 0 < (z s + (χ.weight.natAbs : ℂ) / 2).re
      simpa only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re] using
        (add_pos_of_pos_of_nonneg hs.2 (div_nonneg (Nat.cast_nonneg (α := ℝ) χ.weight.natAbs) (by norm_num : (0 : ℝ) ≤ 2)))
    have hnt : 0 < ((n : ℂ) * t s).re := by simpa using mul_pos hnR ht
    have htp : 0 < (1 + t s).re := by simpa using add_pos one_pos ht
    have hntp : 0 < (1 + n * t s).re := by simpa using add_pos one_pos hnt
    have hD := gammaComplex_denominator_ne_zero_of_re_pos hntp
    have hratio := (kpComplexAdjacentMWScalarConversion (t := t s) (t' := 0) n hα
      (gammaComplex_denominator_ne_zero_of_re_pos htp) hD
      (gammaComplex_denominator_ne_zero_of_re_pos hnt) hMW').1
    have hHJ : H s = (ΓD (n * t s) / ΓD (1 + n * t s)) * J := by
      apply mul_left_cancel₀ hD
      rw [hval s hs.2]
      field_simp
      rfl
    have hN : ((P.num s).val (f s)).val g = P.den s * M := by
      have h := smul_inv_smul₀ hPs (P.num s)
      exact (congrArg (fun A : _ => (A.val (f s)).val g) h).symm
    rw [hHJ, hratio, hN]
    field_simp
  exact eqOn_of_isPreconnected_of_eventuallyEq
    (P.den_differentiable.differentiableOn.mul (hH.const_mul α))
    (hnum.differentiableOn.const_mul _) hS hSc.isPreconnected (hUs s₀ hs₀) hlocal

end Langlands.KazhdanPatterson
