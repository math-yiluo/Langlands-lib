import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

/-! # A large subspace estimate for accretive operators -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped InnerProductSpace Classical
open Module Module.End
namespace Langlands.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Accretivity together with an upper bound on the moduli of the eigenvalues. -/
def HasAccretiveSpectrumBound (D : Module.End ℂ E) (R : ℝ) : Prop :=
  (∀ x, 0 ≤ (⟪x, D x⟫_ℂ).re) ∧ ∀ z, D.HasEigenvalue z → ‖z‖ ≤ R

variable [FiniteDimensional ℂ E]

private theorem det_bound (T : Module.End ℂ E) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ z, T.HasEigenvalue z → ‖z‖ ≤ B) : ‖T.det‖ ≤ B ^ finrank ℂ E := by
  have h := IsAlgClosed.splits T.charpoly
  have hp (s : Multiset ℂ) (hs' : ∀ z ∈ s, ‖z‖ ≤ B) : ‖s.prod‖ ≤ B ^ s.card := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons z s ih =>
      rw [Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
      exact mul_le_mul (hs' z (by simp)) (ih fun w hw => hs' w (by simp [hw]))
        (norm_nonneg _) hB
  rw [det_eq_prod_roots_charpoly_of_splits h, ← T.charpoly_natDegree,
    h.natDegree_eq_card_roots]
  exact hp _ fun z hz => hs z ((hasEigenvalue_iff_isRoot_charpoly T z).mpr
    ((Polynomial.mem_roots T.charpoly_monic.ne_zero).mp hz))

private theorem high_count {n : ℕ} (a : Fin n → ℝ) {B : ℝ} (hB : 1 < B)
    (ha : ∀ i, 1 ≤ a i) (h : ∏ i, a i ≤ B ^ n) :
    2 * (Finset.univ.filter fun i => B ^ 2 < a i).card ≤ n := by
  let S := Finset.univ.filter fun i => B ^ 2 < a i
  have hl : B ^ (2 * S.card) ≤ B ^ n := calc
    _ = ∏ i ∈ S, B ^ 2 := by rw [pow_mul, Finset.prod_const]
    _ = ∏ i, if i ∈ S then B ^ 2 else 1 := by rw [← Finset.prod_filter]; simp
    _ ≤ ∏ i, a i := by
      refine Finset.prod_le_prod₀ (fun i _ => by split <;> positivity) fun i _ => ?_
      split
      · next hi => exact (Finset.mem_filter.mp hi).2.le
      · exact ha i
    _ ≤ _ := h
  exact (pow_le_pow_iff_right₀ hB).mp hl

private theorem large_subspace (T : Module.End ℂ E) {B : ℝ} (hB : 1 < B)
    (hT : ∀ x, ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2) (hd : ‖T.det‖ ≤ B ^ finrank ℂ E) :
    ∃ V : Submodule ℂ E, finrank ℂ E ≤ 2 * finrank ℂ V ∧
      ∀ x ∈ V, ‖T x‖ ^ 2 ≤ B ^ 4 * ‖x‖ ^ 2 := by
  let n := finrank ℂ E
  have hg := T.isSymmetric_adjoint_comp_self
  let b := hg.eigenvectorBasis (n := n) rfl
  let a := hg.eigenvalues (n := n) rfl
  have ha (i : Fin n) : 1 ≤ a i := by
    have ht := hT (b i)
    have he : ⟪T (b i), T (b i)⟫_ℂ = (a i : ℂ) := by
      rw [← T.adjoint_inner_right, ← LinearMap.comp_apply, hg.apply_eigenvectorBasis,
        inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
      simp [a]
    have hn := congrArg Complex.re he
    simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re] at hn
    simpa [b.orthonormal.1 i, hn] using ht
  have hp : ∏ i, a i ≤ (B ^ 2) ^ n := by
    have he : (∏ i, a i) = ‖T.det‖ ^ 2 := by
      apply Complex.ofReal_injective
      rw [← T.normDet_eq_norm_det, ← RCLike.ofReal_eq_complex_ofReal,
        T.normDet_sq, hg.det_eq_prod_eigenvalues (n := n) rfl]
      simp [a]
    rw [he, ← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hd 2
  let S := Finset.univ.filter fun i => (B ^ 2) ^ 2 < a i
  have hs : 2 * S.card ≤ n := high_count a (one_lt_pow₀ hB (by decide)) ha hp
  let f : E →ₗ[ℂ] (S → ℂ) := LinearMap.pi fun i => (innerₛₗ ℂ (b i.val))
  refine ⟨LinearMap.ker f, ?_, fun x hx => ?_⟩
  · have hr := f.finrank_range_add_finrank_ker
    have hl := Submodule.finrank_le (LinearMap.range f)
    rw [Module.finrank_pi, Fintype.card_coe] at hl
    change 2 * S.card ≤ finrank ℂ E at hs
    omega
  · have he : ‖T x‖ ^ 2 = ∑ i, a i * ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
      have hinner := b.sum_inner_mul_inner x ((T.adjoint ∘ₗ T) x)
      rw [LinearMap.comp_apply, T.adjoint_inner_right] at hinner
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at hinner
      apply Complex.ofReal_injective
      rw [← hinner, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := hg.eigenvectorBasis_apply_self_apply (n := n) rfl x i
      simp only [OrthonormalBasis.repr_apply_apply, RCLike.ofReal_eq_complex_ofReal] at hi
      change _ * ⟪b i, (T.adjoint ∘ₗ T) x⟫_ℂ = _
      rw [hi, Complex.ofReal_mul, ← mul_assoc, mul_comm _ (a i : ℂ), mul_assoc,
        ← inner_conj_symm x (b i), Complex.conj_mul']
      rw [Complex.ofReal_pow]
    rw [he, ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ S
    · have hxi : ⟪b i, x⟫_ℂ = 0 := congrFun (LinearMap.mem_ker.mp hx) ⟨i, hi⟩
      simp [hxi]
    · have hle : (a i) ≤ (B ^ 2) ^ 2 := le_of_not_gt fun h => hi (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h⟩)
      rw [← pow_mul] at hle
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- At least half the dimensions have a common quadratic bound for the norm
of the operator, without any assumption on the conditioning of eigenvectors. -/
theorem HasAccretiveSpectrumBound.exists_subspace {D : Module.End ℂ E} {R : ℝ}
    (h : HasAccretiveSpectrumBound D R) (hR : 0 < R) :
    ∃ V : Submodule ℂ E, finrank ℂ E ≤ 2 * finrank ℂ V ∧
      ∀ x ∈ V, ‖D x‖ ≤ (1 + R) ^ 2 * ‖x‖ := by
  let T := LinearMap.id + D
  have hb : 1 < 1 + R := by linarith
  have hd : ‖T.det‖ ≤ (1 + R) ^ finrank ℂ E := by
    refine det_bound T (by positivity) fun z hz => ?_
    obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
    have hDx : D.HasEigenvector (z - 1) x := by
      refine ⟨mem_eigenspace_iff.mpr ?_, hx.2⟩
      have he : x + D x = z • x := hx.apply_eq_smul
      rw [sub_smul, one_smul, ← he, add_sub_cancel_left]
    calc
      ‖z‖ = ‖(1 : ℂ) + (z - 1)‖ := by congr 1; abel
      _ ≤ ‖(1 : ℂ)‖ + ‖z - 1‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_one]; exact add_le_add_right (h.2 _ (hasEigenvalue_of_hasEigenvector hDx)) _
  have he (x : E) : ‖x‖ ^ 2 + ‖D x‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
    change _ ≤ ‖x + D x‖ ^ 2
    rw [norm_add_sq (𝕜 := ℂ)]
    change _ ≤ ‖x‖ ^ 2 + 2 * (⟪x, D x⟫_ℂ).re + ‖D x‖ ^ 2
    linarith [h.1 x]
  obtain ⟨V, hV, hT⟩ := large_subspace T hb
    (fun x => (le_add_of_nonneg_right (sq_nonneg _)).trans (he x)) hd
  refine ⟨V, hV, fun x hx => ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, ← pow_mul]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans ((he x).trans (hT x hx))

end Langlands.Analysis
