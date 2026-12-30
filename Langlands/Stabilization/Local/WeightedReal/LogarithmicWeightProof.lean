import Langlands.Stabilization.Local.WeightedReal.LogarithmicWeight
import Langlands.Stabilization.Local.WeightedReal.SpectralVariationProof
import Langlands.Endoscopy.Weighted.TwistedWeightLimitProof
import Langlands.LinearAlgebra.GMFamilyChamberFaces
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Computing the homogeneous term on one regular spectral line -/

noncomputable section

open Classical Filter Langlands.GMFamily Langlands.Endoscopy.Weighted
open scoped ContDiff Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

namespace LogWeight

private theorem exp_deriv (z : ℂ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => Complex.exp (z * t)) 0 = z ^ n := by
  have hd : deriv (fun t : ℝ => Complex.exp (z * t)) = fun t : ℝ => Complex.exp (z * t) * z := by
    funext t
    simpa using (((hasDerivAt_id' t).ofReal_comp.const_mul z).cexp.deriv)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', hd, iteratedDeriv_mul_const_field, ih, pow_succ]

private theorem coefficient (n : ℕ) {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) :
    iteratedDeriv n (fun t : ℝ => t ^ n • g t) 0 = (n.factorial : ℂ) * g 0 := by
  have hf : ContDiffWithinAt ℝ n (fun t : ℝ => t ^ n) Set.univ 0 :=
    (contDiff_id.pow n).contDiffWithinAt
  have hh : ContDiffWithinAt ℝ n g Set.univ 0 := (hg.of_le (by simp)).contDiffWithinAt
  have he := iteratedDerivWithin_smul (n := n) (Set.mem_univ (0 : ℝ)) uniqueDiffOn_univ hf hh
  simp only [iteratedDerivWithin_univ, iteratedDeriv_fun_pow_zero] at he
  change iteratedDeriv n ((fun t : ℝ => t ^ n) • g) 0 = _
  rw [he, Finset.sum_eq_single n]
  · simp [Complex.real_smul]
  · intro i _ hi
    simp [hi]
  · simp

private theorem evaluate {A : Type*} (s : Finset A) (n : ℕ) (z d : A → ℂ) {g : ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) (he : ∀ t : ℝ, t ≠ 0 →
      t ^ n • g t = ∑ i ∈ s, Complex.exp (z i * t) * d i) :
    g 0 = (∑ i ∈ s, z i ^ n * d i) / (n.factorial : ℂ) := by
  let f := fun i (t : ℝ) => Complex.exp (z i * t) * d i
  have hf (i) : ContDiff ℝ ∞ (f i) := by
    unfold f
    exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp.mul contDiff_const
  have eq : (fun t : ℝ => t ^ n • g t) = fun t => ∑ i ∈ s, f i t := by
    apply Continuous.ext_on (dense_compl_singleton (0 : ℝ))
      ((continuous_id.pow n).smul hg.continuous) (continuous_finsetSum _ fun i _ => (hf i).continuous)
    exact fun t ht => he t ht
  have hc := coefficient n hg
  rw [eq, iteratedDeriv_fun_sum (f := f) (fun i _ => ((hf i).of_le (by simp)).contDiffAt)] at hc
  rw [eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero n), mul_comm, ← hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold f
  rw [iteratedDeriv_mul_const_field, exp_deriv]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

private theorem chamber_degree (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {P : Finset E} (hP : P ∈ parabolics R a) :
    Fintype.card (simpleRoots a P) = Module.finrank ℝ (relativeSpace R a) := by
  obtain ⟨hli, hs⟩ := simpleRoots_basis hR ha hP
  rw [relativeSpace, ← hs, finrank_span_eq_card hli]

private theorem formula (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {Λ : StrongDual ℝ a} (hΛ : Λ ∈ weightRegular R a)
    (z : Finset E → ℂ) (c : Finset E → StrongDual ℝ a → ℂ) (hc : IsFamily R a c)
    (he : ∀ P ∈ parabolics R a, ∀ t : ℝ, c P (t • Λ) = Complex.exp (z P * t)) :
    let n := Module.finrank ℝ (relativeSpace R a)
    familyZeroValue R a c = (∑ P ∈ parabolics R a, z P ^ n * (theta a P Λ)⁻¹) /
      (n.factorial : ℂ) := by
  intro n
  obtain ⟨F, hf, hv⟩ := smoothExtension R a hR ha c hc
  have : (𝓝[weightRegular R a] 0).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (dense_weightRegular hR ha 0)
  have h0 : familyZeroValue R a c = F 0 := by
    refine Tendsto.limUnder_eq (((hf.continuous.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_)
    exact eventually_nhdsWithin_of_forall hv
  let g := fun t : ℝ => F (t • Λ)
  let L : ℝ →L[ℝ] StrongDual ℝ a := ContinuousLinearMap.toSpanSingleton ℝ Λ
  have hL : ContDiff ℝ ∞ L := ContinuousLinearMap.contDiff _
  have hg : ContDiff ℝ ∞ g := hf.comp hL
  rw [h0, show F 0 = g 0 by simp [g]]
  refine evaluate _ _ _ _ hg ?_
  intro t ht
  have hn : (t : ℂ) ^ n ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht)
  have hs (P) (hp : P ∈ parabolics R a) : theta a P (t • Λ) = (t : ℂ) ^ n * theta a P Λ := by
    rw [theta_scale_param, chamber_degree hR ha hp]
  unfold g
  rw [hv _ (fun P hp => by rw [hs P hp]; exact mul_ne_zero hn (hΛ P hp)),
    Complex.real_smul, Complex.ofReal_pow, cM, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P hp => ?_
  rw [he P hp, hs P hp, mul_inv_rev, mul_left_comm, mul_left_comm ((t : ℂ) ^ n),
    mul_inv_cancel₀ hn, mul_one]

end LogWeight

open LogWeight in
theorem logarithmicWeight {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E) : LogarithmicWeightStatement R a := by
  unfold LogarithmicWeightStatement
  intro hR ha n Λ hΛ
  refine ⟨formula hR ha hΛ, ?_⟩
  intro I _ b
  refine ⟨fun j => (∑ P ∈ parabolics R a, (∏ k, b P (j k)) * (theta a P Λ)⁻¹) /
    (n.factorial : ℂ), fun u c hc he => ?_⟩
  rw [formula hR ha hΛ (fun P => ∑ i, b P i * u i) c hc he]
  simp only [Finset.sum_pow', Fintype.piFinset_univ, Finset.prod_mul_distrib,
    ← Complex.ofReal_prod, Finset.sum_mul, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun P _ => ?_
  ring

end Langlands.Stabilization.Local.WeightedReal
