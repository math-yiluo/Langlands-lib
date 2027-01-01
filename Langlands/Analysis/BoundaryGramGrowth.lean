import Langlands.Analysis.AccretiveSubspaceBound
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # A boundary Gram identity for growing modes -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open scoped InnerProductSpace ComplexConjugate Classical
open Module Module.End
namespace Langlands.Analysis

variable {I E B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]

/-- The boundary values `b` recover the Hermitian part of differentiation on
vectors `w` with complex exponential rates `t`. -/
def HasBoundaryGram (w : I → E) (b : I → B) (t : I → ℂ) : Prop :=
  ∀ i j, ⟪b i, b j⟫_ℂ = (conj (t i) + t j) * ⟪w i, w j⟫_ℂ

namespace HasBoundaryGram
variable [Fintype I] {w : I → E} {b : I → B} {t : I → ℂ} (h : HasBoundaryGram w b t)
local notation "L" => Fintype.linearCombination ℂ
local notation "W" => LinearMap.range (L w)
local notation "J" => LinearMap.rangeRestrict (L w)
local notation "K" => LinearMap.rangeRestrict (L b)
include h

/-- Polarized boundary formula on arbitrary combinations. -/
theorem pairing (x y : I → ℂ) :
    ⟪L b x, L b y⟫_ℂ = ⟪L w (t * x), L w y⟫_ℂ + ⟪L w x, L w (t * y)⟫_ℂ := by
  simp only [Fintype.linearCombination_apply, sum_inner, inner_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [inner_smul_left, inner_smul_right, Pi.mul_apply, map_mul, h i j]
  ring

/-- Both boundary evaluation and differentiation respect all the linear
relations of the vectors. -/
theorem zero (x : I → ℂ) (hx : L w x = 0) : L b x = 0 ∧ L w (t * x) = 0 := by
  have hb : L b x = 0 := by
    apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
    rw [h.pairing, hx, inner_zero_left, inner_zero_right, add_zero]
  refine ⟨hb, (inner_self_eq_zero (𝕜 := ℂ)).mp ?_⟩
  have he := h.pairing x (t * x)
  rw [hb, hx, inner_zero_left, inner_zero_left, add_zero] at he
  exact he.symm

/-- The derivative and boundary evaluation induced on the synthesis range. -/
theorem maps : ∃ (D : Module.End ℂ W) (P : W →ₗ[ℂ] LinearMap.range (L b)),
    (∀ x, D (J x) = J (t * x)) ∧ ∀ x, P (J x) = K x := by
  let M : Module.End ℂ (I → ℂ) := LinearMap.mul ℂ _ t
  have hk (x : I → ℂ) (hx : x ∈ LinearMap.ker J) :=
    h.zero x (congrArg Subtype.val (LinearMap.mem_ker.mp hx))
  have hD : LinearMap.ker J ≤ LinearMap.ker ((J).comp M) := fun x hx =>
    LinearMap.mem_ker.mpr (Subtype.ext (hk x hx).2)
  have hP : LinearMap.ker J ≤ LinearMap.ker K := fun x hx =>
    LinearMap.mem_ker.mpr (Subtype.ext (hk x hx).1)
  refine ⟨(J).liftOfSurjective (L w).surjective_rangeRestrict ⟨_, hD⟩,
    (J).liftOfSurjective (L w).surjective_rangeRestrict ⟨_, hP⟩, ?_, ?_⟩
  · intro x
    rw [LinearMap.equivOfSurjective_apply]
    rfl
  · intro x
    rw [LinearMap.equivOfSurjective_apply]

theorem spectrumBound {D : Module.End ℂ W} (hD : ∀ x, D (J x) = J (t * x))
    {R : ℝ} (ht : ∀ i, ‖t i‖ ≤ R) : HasAccretiveSpectrumBound D R := by
  constructor
  · intro v
    obtain ⟨x, rfl⟩ := (L w).surjective_rangeRestrict v
    rw [hD]
    change 0 ≤ (⟪L w x, L w (t * x)⟫_ℂ).re
    have he := congrArg Complex.re (h.pairing x x)
    rw [← inner_conj_symm (L w (t * x)) (L w x), Complex.add_re, Complex.conj_re,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re] at he
    linarith [sq_nonneg ‖L b x‖]
  · intro z hz
    by_contra! hR
    have hsurj : Function.Surjective (D - z • (1 : Module.End ℂ W)) := by
      intro v
      obtain ⟨x, rfl⟩ := (L w).surjective_rangeRestrict v
      let y (i : I) := x i / (t i - z)
      refine ⟨J y, ?_⟩
      rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply, hD, ← map_smul, ← map_sub]
      congr 1
      funext i
      have hi : t i - z ≠ 0 := sub_ne_zero.mpr (fun e => ((ht i).trans_lt hR).ne
        (congrArg norm e))
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, y]
      rw [← sub_mul, mul_div_cancel₀ _ hi]
    rw [hasEigenvalue_iff, eigenspace_def, ne_eq, LinearMap.ker_eq_bot] at hz
    exact hz (LinearMap.injective_iff_surjective.mpr hsurj)

/-- Distinct rates with nonzero boundary data give distinct independent vectors. -/
theorem card_le (hi : Function.Injective t) (hb : ∀ i, b i ≠ 0) :
    Fintype.card I ≤ finrank ℂ W := by
  obtain ⟨D, _, hD, _⟩ := h.maps
  let v (i : I) := J (Pi.single i 1)
  suffices ∀ i, D.HasEigenvector (t i) (v i) from
    (D.eigenvectors_linearIndependent' _ hi _ this).fintype_card_le_finrank
  intro i
  refine ⟨mem_eigenspace_iff.mpr ?_, fun hv => hb i ?_⟩
  · unfold v
    rw [hD, ← map_smul]
    congr 1
    funext j
    by_cases hij : j = i <;> simp [hij]
  · have he := (h.zero (Pi.single i 1) (congrArg Subtype.val hv)).1
    simpa using he

/-- At one real threshold the shifted pairing on the boundary kernel is the
sum of the threshold contribution and the positive derivative energy. -/
theorem energy (μ : ℝ) (x : I → ℂ) (hx : L b x = 0) :
    (⟪L w x, L w (fun i => (μ - t i ^ 2) * x i)⟫_ℂ).re =
      μ * ‖L w x‖ ^ 2 + ‖L w (t * x)‖ ^ 2 := by
  have he := h.pairing x (t * x)
  rw [hx, inner_zero_left] at he
  have hf : (fun i => ((μ : ℂ) - t i ^ 2) * x i) = (μ : ℂ) • x - t * (t * x) := by
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring
  have ht : ⟪L w x, L w (t * (t * x))⟫_ℂ = -⟪L w (t * x), L w (t * x)⟫_ℂ := by
    exact eq_neg_of_add_eq_zero_right he.symm
  rw [hf, map_sub, map_smul, inner_sub_right, inner_smul_right, ht, sub_neg_eq_add]
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re]

/-- After losing at most the boundary rank, half of the dimensions give
boundary-free combinations with a polynomial bound on the shifted energy. -/
theorem exists_subspace (hi : Function.Injective t) (hb : ∀ i, b i ≠ 0) (μ : ℝ)
    {R : ℝ} (hR : 0 < R) (ht : ∀ i, ‖t i‖ ≤ R) :
    ∃ V : Submodule ℂ E, FiniteDimensional ℂ V ∧
      Fintype.card I ≤ 2 * (finrank ℂ (LinearMap.range (L b)) + finrank ℂ V) ∧
      ∀ v ∈ V, ∃ x : I → ℂ, L b x = 0 ∧ L w x = v ∧
        (⟪v, L w (fun i => (μ - t i ^ 2) * x i)⟫_ℂ).re ≤
          (μ + (1 + R) ^ 4) * ‖v‖ ^ 2 := by
  obtain ⟨D, P, hD, hP⟩ := h.maps
  obtain ⟨A, ha, hA⟩ := (h.spectrumBound hD ht).exists_subspace hR
  let f := P.domRestrict A
  let j : LinearMap.ker f →ₗ[ℂ] E := ((W).subtype.comp A.subtype).domRestrict (LinearMap.ker f)
  refine ⟨LinearMap.range j, inferInstance, ?_, ?_⟩
  · have hinj : Function.Injective j := fun _ _ he => Subtype.ext (Subtype.ext (Subtype.ext he))
    rw [LinearMap.finrank_range_of_inj hinj]
    have he := f.finrank_range_add_finrank_ker
    have hl := Submodule.finrank_le (LinearMap.range f)
    have hc := h.card_le hi hb
    omega
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := (L w).surjective_rangeRestrict y.val.val
    have hb' : L b x = 0 := by
      have hp : P y.val.val = 0 := LinearMap.mem_ker.mp y.property
      rw [← hx, hP] at hp
      exact congrArg Subtype.val hp
    have hv : L w x = j y := congrArg Subtype.val hx
    refine ⟨x, hb', hv, ?_⟩
    rw [← hv, h.energy μ x hb', add_mul]
    have hd := hA (J x) (hx.symm ▸ y.val.property)
    rw [hD] at hd
    change ‖L w (t * x)‖ ≤ (1 + R) ^ 2 * ‖L w x‖ at hd
    have hh := pow_le_pow_left₀ (norm_nonneg _) hd 2
    rw [mul_pow, ← pow_mul] at hh
    exact add_le_add_right hh _

end HasBoundaryGram
end Langlands.Analysis
