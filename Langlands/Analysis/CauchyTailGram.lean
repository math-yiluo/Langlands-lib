import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination

/-! # A finite-dimensional estimate for exponential tails -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped InnerProductSpace ComplexConjugate

namespace Langlands.Analysis

variable {I E P W B : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]

/-- The Gram relation for tails with boundary vectors `b` and positive
exponential rates `d`. The inner product of two tails has the Cauchy factor
`1 / (d i + d j)`. -/
def HasCauchyTail (w : I → W) (b : I → B) (d : I → ℝ) : Prop :=
  (∀ i, 0 < d i) ∧ ∀ i j, ⟪b i, b j⟫_ℂ = (d i + d j : ℂ) * ⟪w i, w j⟫_ℂ

namespace HasCauchyTail

variable {e : I → E} {p : I → P} {w : I → W} {b : I → B} {d s : I → ℝ} {R : ℝ}
  (h : HasCauchyTail w b d) (he : Orthonormal ℂ e)
  (hsplit : ∀ i j, ⟪e i, e j⟫_ℂ = ⟪p i, p j⟫_ℂ + ⟪w i, w j⟫_ℂ)
  (hb : ∀ i j, s i + d i ^ 2 ≠ s j + d j ^ 2 → ⟪b i, b j⟫_ℂ = 0)
  (hR : ∀ i, s i + d i ^ 2 ≤ R)

include h he hsplit hb hR

private theorem entry (i j : I) :
    let k (a : I) : ℂ := Real.sqrt (R - (s a + d a ^ 2))
    (R : ℂ) * ⟪p i, p j⟫_ℂ + d j * ⟪b i, b j⟫_ℂ =
      (s j : ℂ) * ⟪p i, p j⟫_ℂ + d i * (d j : ℂ) * ⟪e i, e j⟫_ℂ +
      d i * (d j : ℂ) * ⟪w i, w j⟫_ℂ + k i * k j * ⟪p i, p j⟫_ℂ := by
  intro k
  have hd : (d j : ℂ) ^ 2 * ⟪e i, e j⟫_ℂ = d i * (d j : ℂ) * ⟪e i, e j⟫_ℂ := by
    by_cases hij : i = j
    · rw [hij, sq]
    · rw [he.inner_eq_zero hij, mul_zero, mul_zero]
  have hk : k i * k j * ⟪p i, p j⟫_ℂ =
      ((R : ℂ) - (s j + (d j : ℂ) ^ 2)) * ⟪p i, p j⟫_ℂ := by
    by_cases hij : s i + d i ^ 2 = s j + d j ^ 2
    · dsimp only [k]
      rw [hij, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr (hR j))]
      push_cast
      rfl
    · have hw : ⟪w i, w j⟫_ℂ = 0 := by
        have hz := hb i j hij
        rw [h.2 i j] at hz
        exact (mul_eq_zero.mp hz).resolve_left (by
          rw [← Complex.ofReal_add]
          exact Complex.ofReal_ne_zero.mpr (add_pos (h.1 i) (h.1 j)).ne')
      have hp := hsplit i j
      rw [he.inner_eq_zero (show i ≠ j from fun hij' => hij (hij' ▸ rfl)), hw, add_zero] at hp
      rw [← hp, mul_zero, mul_zero]
  rw [hk, ← hd, h.2, hsplit]
  ring

variable [Fintype I]
local notation "L" => Fintype.linearCombination ℂ

/-- On the kernel of the boundary map, the compressed spectral pairing is
bounded above by the largest threshold times the squared norm. The extra
nonnegative term controls the coefficients even for very small rates. -/
theorem energy_le (x : I → ℂ) (hx : L b x = 0) :
    (⟪L p x, L p (fun i => s i * x i)⟫_ℂ).re + ‖L e (fun i => d i * x i)‖ ^ 2 ≤
      R * ‖L p x‖ ^ 2 := by
  let k (i : I) := Real.sqrt (R - (s i + d i ^ 2))
  let y (i : I) := d i * x i
  let z (i : I) := k i * x i
  have heq : (R : ℂ) * ⟪L p x, L p x⟫_ℂ + ⟪L b x, L b y⟫_ℂ =
      ⟪L p x, L p (fun i => s i * x i)⟫_ℂ + ⟪L e y, L e y⟫_ℂ +
      ⟪L w y, L w y⟫_ℂ + ⟪L p z, L p z⟫_ℂ := by
    simp only [Fintype.linearCombination_apply, sum_inner, inner_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [inner_smul_left, inner_smul_right, y, z, map_mul, Complex.conj_ofReal]
    have hij := h.entry he hsplit hb hR i j
    change (R : ℂ) * _ + _ = _ + (k i : ℂ) * (k j : ℂ) * _ at hij
    linear_combination (conj (x i) * x j) * hij
  rw [hx, inner_zero_left, add_zero] at heq
  have ha := congrArg Complex.re heq
  simp only [Complex.add_re, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at ha
  change (⟪L p x, L p (fun i => s i * x i)⟫_ℂ).re + ‖L e y‖ ^ 2 ≤ _
  rw [ha]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))

/-- Truncation is injective on the coefficient space of combinations whose
boundary value vanishes. No uniform lower bound on `d` is needed. -/
theorem injective_on_ker :
    Function.Injective ((L p).domRestrict (LinearMap.ker (L b))) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  change L p x.val = 0 at hx
  have ha := h.energy_le he hsplit hb hR x.val (LinearMap.mem_ker.mp x.property)
  rw [hx, inner_zero_left, Complex.zero_re, zero_add, norm_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero] at ha
  have hz := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm ha (sq_nonneg _)))
  rw [← map_zero (L e)] at hz
  have hy := he.linearIndependent.fintypeLinearCombination_injective hz
  apply Subtype.ext
  funext i
  exact (mul_eq_zero.mp (congrFun hy i)).resolve_left (Complex.ofReal_ne_zero.mpr (h.1 i).ne')

/-- The projected zero-boundary subspace accounts for exactly the total
dimension minus the rank of the boundary vectors. -/
theorem exists_subspace :
    ∃ V : Submodule ℂ P, FiniteDimensional ℂ V ∧
      Module.finrank ℂ (LinearMap.range (L b)) + Module.finrank ℂ V = Fintype.card I ∧
      ∀ v ∈ V, ∃ x : I → ℂ, L b x = 0 ∧ L p x = v ∧
        (⟪v, L p (fun i => s i * x i)⟫_ℂ).re ≤ R * ‖v‖ ^ 2 := by
  let f := (L p).domRestrict (LinearMap.ker (L b))
  refine ⟨LinearMap.range f, inferInstance, ?_, ?_⟩
  · have hf : Function.Injective f := h.injective_on_ker he hsplit hb hR
    rw [LinearMap.finrank_range_of_inj hf, LinearMap.finrank_range_add_finrank_ker,
      Module.finrank_pi]
  · rintro _ ⟨x, rfl⟩
    have hx := LinearMap.mem_ker.mp x.property
    exact ⟨x.val, hx, rfl, (le_add_of_nonneg_right (sq_nonneg _)).trans
      (h.energy_le he hsplit hb hR x.val hx)⟩

end HasCauchyTail
end Langlands.Analysis
