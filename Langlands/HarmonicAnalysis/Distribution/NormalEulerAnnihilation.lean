import Langlands.HarmonicAnalysis.Distribution.NormalEulerTest
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Multilinear.Basis

/-! # Local annihilating polynomials for a normal Euler action -/

noncomputable section

open Function Polynomial Set TopologicalSpace
open scoped ContDiff Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.HarmonicAnalysis

variable {ι : Type*} [Fintype ι]

/-- The product of the linear factors for the normal Euler weights through
all orders less than `n`. -/
def normalEulerPolynomial (a : ι → ℝ) (b : ℝ) (n : ℕ) : ℝ[X] :=
  ∏ k ∈ Finset.range n, ∏ u : Fin k → ι, (X - C (-b - ∑ i, a (u i)))

theorem normalEulerPolynomial_monic (a : ι → ℝ) (b : ℝ) (n : ℕ) :
    (normalEulerPolynomial a b n).Monic :=
  monic_prod_of_monic _ _ (fun _ _ ↦ monic_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _))

/-- Every complex root of the normal Euler polynomial is real and is at most
the negative correction when the normal weights are nonnegative. -/
theorem normalEulerPolynomial_root_real_le (a : ι → ℝ) (b : ℝ) (n : ℕ)
    (ha : ∀ i, 0 ≤ a i) {z : ℂ}
    (hz : (normalEulerPolynomial a b n).eval₂ Complex.ofRealHom z = 0) :
    z = (z.re : ℂ) ∧ z.re ≤ -b := by
  change eval₂RingHom Complex.ofRealHom z (normalEulerPolynomial a b n) = 0 at hz
  simp only [normalEulerPolynomial, map_prod] at hz
  obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hz
  obtain ⟨u, _, hu⟩ := Finset.prod_eq_zero_iff.mp hk
  change (X - C (-b - ∑ i, a (u i))).eval₂ Complex.ofRealHom z = 0 at hu
  rw [eval₂_sub, eval₂_X, eval₂_C] at hu
  change z - ((-b - ∑ i, a (u i) : ℝ) : ℂ) = 0 at hu
  rw [sub_eq_zero.mp hu]
  simp only [Complex.ofReal_re, true_and]
  exact sub_le_self _ (Finset.sum_nonneg fun i _ ↦ ha (u i))

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {U : Opens E} {V : Opens W}

local notation "Test" => 𝓓(productTestDomain U V, ℝ)

private def VanishingNormalJets (k : ℕ) (f : Test) : Prop :=
  ∀ x : E, ∀ j < k, transverseProductJetCLM j f x = 0

private theorem vanishingNormalJets_shiftedNormalEulerTest (A : W →L[ℝ] W)
    (b : ℝ) {k : ℕ} {f : Test} (hf : VanishingNormalJets k f) :
    VanishingNormalJets k (shiftedNormalEulerTest A b f) := by
  intro x j hj
  rw [transverseProductJetCLM_shiftedNormalEulerTest A b f x j
    (fun i hi ↦ hf x i (hi.trans hj)), hf x j hj, map_zero, neg_zero, smul_zero, sub_zero]

variable (A : W →L[ℝ] W) (b : ℝ) (e : Module.Basis ι ℝ W) (a : ι → ℝ)
  (he : ∀ i, A (e i) = a i • e i)

local notation "N" => (shiftedNormalEulerTest (U := U) (V := V) A b)
local notation "w(" u ")" => (-b - ∑ i, a (u i))

omit [Fintype ι] in
include he in
private theorem normalEulerTest_pow (k : ℕ) (f : Test) (hf : VanishingNormalJets k f) (n : ℕ) :
    VanishingNormalJets k ((N ^ n) f) ∧ tsupport ((N ^ n) f) ⊆ tsupport f ∧
      ∀ (x : E) (u : Fin k → ι),
        transverseProductJetCLM k ((N ^ n) f) x (e ∘ u) =
          w(u) ^ n * transverseProductJetCLM k f x (e ∘ u) := by
  induction n with
  | zero => simpa only [pow_zero, Module.End.one_apply, one_mul] using
      (show VanishingNormalJets k f ∧ tsupport f ⊆ tsupport f ∧
        ∀ x : E, ∀ u : Fin k → ι,
          transverseProductJetCLM k f x (e ∘ u) = transverseProductJetCLM k f x (e ∘ u) from
        ⟨hf, Subset.rfl, fun _ _ ↦ rfl⟩)
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    refine ⟨vanishingNormalJets_shiftedNormalEulerTest A b ih.1,
      (tsupport_shiftedNormalEulerTest_subset A b _).trans ih.2.1, fun x u ↦ ?_⟩
    rw [transverseProductJetCLM_shiftedNormalEulerTest_apply_eigenvectors A b _ x k (ih.1 x)
      (e ∘ u) (a ∘ u) (fun i ↦ he (u i)), ih.2.2 x u, pow_succ', mul_assoc]
    rfl

omit [Fintype ι] in
include he in
private theorem normalEulerTest_aeval (k : ℕ) (f : Test) (hf : VanishingNormalJets k f)
    (p : ℝ[X]) :
    VanishingNormalJets k (aeval N p f) ∧ tsupport (aeval N p f) ⊆ tsupport f ∧
      ∀ (x : E) (u : Fin k → ι),
        transverseProductJetCLM k (aeval N p f) x (e ∘ u) =
          p.eval w(u) * transverseProductJetCLM k f x (e ∘ u) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply]
    refine ⟨fun x j hj ↦ ?_, ?_, fun x u ↦ ?_⟩
    · rw [map_add, add_apply, hp.1 x j hj, hq.1 x j hj, add_zero]
    · exact (tsupport_add _ _).trans (union_subset hp.2.1 hq.2.1)
    · rw [map_add, add_apply, add_apply, hp.2.2 x u, hq.2.2 x u, eval_add, add_mul]
  | monomial n c =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.smul_apply]
    have h := normalEulerTest_pow A b e a he k f hf n
    have hsub : tsupport (c • (N ^ n) f) ⊆ tsupport ((N ^ n) f) := by
      change tsupport (c • ((N ^ n) f : E × W → ℝ)) ⊆ tsupport ((N ^ n) f)
      exact tsupport_smul_subset_right (fun _ : E × W ↦ c) ((N ^ n) f : E × W → ℝ)
    refine ⟨fun x j hj ↦ ?_, hsub.trans h.2.1, fun x u ↦ ?_⟩
    · rw [map_smul, smul_apply, h.1 x j hj, smul_zero]
    · rw [map_smul, smul_apply, smul_apply, smul_eq_mul, h.2.2 x u, eval_monomial, mul_assoc]

include he in
private theorem vanishingNormalJets_aeval_normalEulerPolynomial (n : ℕ) (f : Test) :
    VanishingNormalJets n (aeval N (normalEulerPolynomial a b n) f) := by
  induction n with
  | zero => intro x j hj; omega
  | succ n ih =>
    let g := aeval N (normalEulerPolynomial a b n) f
    let p : ℝ[X] := ∏ u : Fin n → ι, (X - C w(u))
    have hpoly : normalEulerPolynomial a b (n + 1) = p * normalEulerPolynomial a b n := by
      rw [normalEulerPolynomial, Finset.prod_range_succ, mul_comm]
      rfl
    rw [hpoly, map_mul, Module.End.mul_apply]
    have h := normalEulerTest_aeval A b e a he n g ih p
    intro x j hj
    by_cases hj' : j < n
    · exact h.1 x j hj'
    have hjn : j = n := by omega
    subst j
    apply ContinuousMultilinearMap.ext
    intro v
    have hbasis :
        (transverseProductJetCLM n (aeval N p g) x).toMultilinearMap =
          (0 : W [×n]→L[ℝ] ℝ).toMultilinearMap := by
      apply Module.Basis.ext_multilinear (fun _ ↦ e)
      intro u
      change transverseProductJetCLM n (aeval N p g) x (e ∘ u) = 0
      rw [h.2.2 x u]
      have hzero : p.eval w(u) = 0 := by
        unfold p
        rw [eval_prod]
        apply Finset.prod_eq_zero (Finset.mem_univ u)
        simp only [eval_sub, eval_X, eval_C, sub_self]
      rw [hzero, zero_mul]
    exact DFunLike.congr_fun hbasis v

include he in
/-- On each fixed compact support, a distribution supported on the zero
section is annihilated by the normal Euler polynomial through its local
distribution order. -/
theorem eval_aeval_normalEulerPolynomial_eq_zero [FiniteDimensional ℝ E]
    (T : 𝓓'(productTestDomain U V, ℂ))
    (hT : Distribution.IsVanishingOn T {p : E × W | p.2 ≠ 0})
    {K : Compacts (E × W)} (hK : (K : Set (E × W)) ⊆ productTestDomain U V)
    (f : Test) (hf : tsupport f ⊆ K) :
    T (aeval N (normalEulerPolynomial a b (smoothDistributionCompactOrder T hK + 1)) f) = 0 := by
  let m := smoothDistributionCompactOrder T hK + 1
  let g := aeval N (normalEulerPolynomial a b m) f
  have hg : tsupport g ⊆ K :=
    ((normalEulerTest_aeval A b e a he 0 f (fun _ _ hj ↦ by omega) _).2.1).trans hf
  let gK : 𝓓_{K}(E × W, ℝ) :=
    ContDiffMapSupportedIn.of_support_subset g.contDiff (subset_tsupport _ |>.trans hg)
  have hgK : TestFunction.ofSupportedIn hK gK = g := by ext; rfl
  change T g = 0
  rw [← hgK]
  apply distribution_eq_zero_of_transverseProductJet T hT hK gK
  intro x j hj v
  have h := vanishingNormalJets_aeval_normalEulerPolynomial A b e a he m f x j (Nat.lt_succ_of_le hj)
  change transverseProductJetCLM j g x = 0 at h
  change iteratedFDeriv ℝ j g (x, 0) (fun i ↦ (0, v i)) = 0
  simpa only [transverseProductJetCLM_apply, zero_apply] using DFunLike.congr_fun h v

end Langlands.HarmonicAnalysis
