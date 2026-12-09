import Langlands.Representation.Archimedean.CompactPolynomialOrbitWeights
import Langlands.Representation.Archimedean.FiniteWeightCoefficient
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # Dimensions and norms of powers of finite translation weights -/

open Function Langlands.Algebra Langlands.Algebra.PolynomialRepresentation
  Langlands.CompactRepresentativeWeights Langlands.FiniteVectors MeasureTheory
open scoped InnerProductSpace Topology

set_option autoImplicit false

namespace Langlands.Archimedean

theorem finrank_homogeneousPolynomial_le {ι : Type*} [Fintype ι] (n : ℕ) :
    Module.finrank ℂ (MvPolynomial.homogeneousSubmodule ι ℂ n) ≤ (n + 1) ^ Fintype.card ι := by
  classical
  let V := MvPolynomial.homogeneousSubmodule ι ℂ n
  let m (j : ι → Fin (n + 1)) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ (j i).val
  let A : V →ₗ[ℂ] ((ι → Fin (n + 1)) → ℂ) :=
    LinearMap.pi fun j ↦ (MvPolynomial.lcoeff ℂ (m j)).comp V.subtype
  have hA : Injective A := by
    intro p q hpq
    apply Subtype.ext
    apply MvPolynomial.ext
    intro e
    by_cases he : e.degree = n
    · let j (i : ι) : Fin (n + 1) := ⟨e i, Nat.lt_succ_of_le ((Finsupp.le_degree i e).trans he.le)⟩
      have hm : m j = e := Finsupp.equivFunOnFinite_symm_coe e
      have h := congrFun hpq j
      change p.val.coeff (m j) = q.val.coeff (m j) at h
      rwa [hm] at h
    · rw [(show p.val.IsHomogeneous n from p.property).coeff_eq_zero he,
        (show q.val.IsHomogeneous n from q.property).coeff_eq_zero he]
  have hr := LinearMap.finrank_le_finrank_of_injective hA
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin] at hr

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]

/-- The left-translation span of one power of a continuous weight. -/
noncomputable def finiteWeightPowerSpan (w : C(K, ℂ)) (n : ℕ) : Submodule ℂ C(K, ℂ) :=
  orbitSpan leftRegular (w ^ n)

omit [CompactSpace K] in
theorem mem_finiteWeightPowerSpan (w : C(K, ℂ)) (n : ℕ) : w ^ n ∈ finiteWeightPowerSpan w n :=
  self_mem_orbitSpan _ _

omit [CompactSpace K] in
theorem leftRegular_mem_finiteWeightPowerSpan (w : C(K, ℂ)) (n : ℕ) (k : K)
    {f : C(K, ℂ)} (hf : f ∈ finiteWeightPowerSpan w n) :
    leftRegular k f ∈ finiteWeightPowerSpan w n :=
  (orbitSubrepresentation leftRegular (w ^ n)).apply_mem_toSubmodule k hf

/-- Each power has a finite translation span with dimension bounded by a
polynomial whose exponent depends on the original translation span. -/
theorem exists_finrank_finiteWeightPowerSpan_le (w : C(K, ℂ)) (hw : w ∈ finiteWeights (K := K)) :
    ∃ d : ℕ, ∀ n : ℕ, FiniteDimensional ℂ (finiteWeightPowerSpan w n) ∧
      Module.finrank ℂ (finiteWeightPowerSpan w n) ≤ (n + 1) ^ d := by
  let X := Module.Dual ℂ (orbitSpan leftRegular w)
  let : FiniteDimensional ℂ (orbitSpan leftRegular w) := (mem_finiteWeights w).mp hw
  let : FiniteDimensional ℂ X := inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ (orbitSpan leftRegular w)))
  let d := Module.finrank ℂ X
  let b : Module.Basis (Fin d) ℂ X := Module.finBasis ℂ X
  let ρ := finiteWeightDualAction w
  have hρ := continuous_finiteWeightDualAction_coefficient w hw
  obtain ⟨x, l, hl⟩ := exists_coefficient_finiteWeightDualAction w
  have hcoeff : (⟨fun k ↦ l (ρ k x), hρ x l⟩ : C(K, ℂ)) = w := ContinuousMap.ext hl
  refine ⟨d, fun n ↦ ?_⟩
  let P := MvPolynomial.homogeneousSubmodule (Fin d) ℂ n
  let : FiniteDimensional ℂ P := finiteDimensional_homogeneousPolynomial n
  let T := homogeneousOrbitWeights b ρ hρ x n
  let S : Subrepresentation leftRegular :=
    { toSubmodule := T.range
      apply_mem_toSubmodule := fun k _ hf ↦ by
        obtain ⟨v, rfl⟩ := hf
        refine ⟨(homogeneousAction b ρ n).dual k v, ContinuousMap.ext fun y ↦ ?_⟩
        exact homogeneousOrbitWeights_translate b ρ hρ x n k y v }
  have hle : finiteWeightPowerSpan w n ≤ T.range := by
    refine orbitSpan_le leftRegular (w ^ n) S ?_
    obtain ⟨u, hu⟩ := exists_homogeneousOrbitWeights_eq_pow b ρ hρ x l n
    exact ⟨u, hu.trans (congrArg (· ^ n) hcoeff)⟩
  refine ⟨Submodule.finiteDimensional_of_le hle, (Submodule.finrank_mono hle).trans ?_⟩
  apply (LinearMap.finrank_range_le T).trans
  rw [Subspace.dual_finrank_eq]
  simpa only [Fintype.card_fin] using (finrank_homogeneousPolynomial_le (ι := Fin d) n)

variable [MeasurableSpace K] [BorelSpace K]
  (ν : Measure K) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

omit [Group K] [IsTopologicalGroup K] [ν.IsHaarMeasure] in
private theorem continuousMap_toLp_norm_sq (f : C(K, ℂ)) :
    ‖ContinuousMap.toLp 2 ν ℂ f‖ ^ 2 = ∫ k, ‖f k‖ ^ 2 ∂ν := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ContinuousMap.inner_toLp]
  have hs (z : ℂ) : z * (starRingEnd ℂ) z = @RCLike.ofReal ℂ _ (‖z‖ ^ 2) := by
    rw [RCLike.ofReal_pow]
    exact RCLike.mul_conj z
  simp_rw [hs, integral_ofReal, RCLike.ofReal_re]

/-- Evaluation at the identity on a finite-dimensional translation-invariant
space has squared norm bounded by the dimension, using the normalized Haar
`L²` norm. -/
theorem norm_sq_eval_one_le_of_finite_translationSpace (V : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ V]
    (hleft : ∀ (k : K) (f : V), leftRegular k f.val ∈ V) (f : V) :
    ‖f.val 1‖ ^ 2 ≤ (Module.finrank ℂ V : ℝ) * ∫ k, ‖f.val k‖ ^ 2 ∂ν := by
  let L : V →ₗ[ℂ] Lp ℂ 2 ν := (ContinuousMap.toLp 2 ν ℂ).toLinearMap.comp V.subtype
  let Y := L.range
  let e := LinearEquiv.ofInjective L ((ContinuousMap.toLp_injective ν).comp Subtype.val_injective)
  let : FiniteDimensional ℂ Y := Module.Finite.of_surjective e.toLinearMap e.surjective
  let q (a : K) : Y →L[ℂ] ℂ := (ContinuousMap.evalCLM ℂ a).comp
    (V.subtypeL.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have hq (a : K) (y : Y) : q a y = (e.symm y).val a := rfl
  have hE (y : Y) : (y : Lp ℂ 2 ν) = ContinuousMap.toLp 2 ν ℂ (e.symm y).val :=
    congrArg Subtype.val (e.apply_symm_apply y).symm
  let shift (a : K) (y : Y) : Y := e ⟨leftRegular a (e.symm y).val, hleft a (e.symm y)⟩
  have hs (a k : K) (y : Y) : q k (shift a y) = q (a⁻¹ * k) y := by
    simp only [hq, shift, LinearEquiv.symm_apply_apply, leftRegular_apply]
  have hshiftNorm (a : K) (y : Y) : ‖shift a y‖ = ‖y‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖(shift a y : Lp ℂ 2 ν)‖ ^ 2 = ‖(y : Lp ℂ 2 ν)‖ ^ 2
    rw [hE (shift a y), hE y, continuousMap_toLp_norm_sq, continuousMap_toLp_norm_sq]
    simp only [shift, LinearEquiv.symm_apply_apply, leftRegular_apply]
    exact integral_mul_left_eq_self (fun k ↦ ‖(e.symm y).val k‖ ^ 2) a⁻¹
  have hconst (a : K) : ‖q a‖ = ‖q 1‖ := by
    apply le_antisymm
    · refine (q a).opNorm_le_bound (norm_nonneg (q 1)) fun y ↦ ?_
      have h := hs a⁻¹ 1 y
      rw [inv_inv, mul_one] at h
      rw [← h, ← hshiftNorm a⁻¹ y]
      exact (q 1).le_opNorm _
    · refine (q 1).opNorm_le_bound (norm_nonneg (q a)) fun y ↦ ?_
      have h := hs a a y
      rw [inv_mul_cancel] at h
      rw [← h, ← hshiftNorm a y]
      exact (q a).le_opNorm _
  let b := stdOrthonormalBasis ℂ Y
  let r (a : K) : Y := (InnerProductSpace.toDual ℂ Y).symm (q a)
  have hdiag (a : K) : ∑ i, ‖(e.symm (b i)).val a‖ ^ 2 = ‖q 1‖ ^ 2 := by
    simp only [← hq, ← InnerProductSpace.toDual_symm_apply]
    rw [b.sum_sq_norm_inner_left]
    change ‖r a‖ ^ 2 = ‖q 1‖ ^ 2
    rw [(InnerProductSpace.toDual ℂ Y).symm.norm_map, hconst]
  have hterm (i : Fin (Module.finrank ℂ Y)) : ∫ a, ‖(e.symm (b i)).val a‖ ^ 2 ∂ν = 1 := by
    rw [← continuousMap_toLp_norm_sq, ← hE (b i)]
    change ‖b i‖ ^ 2 = 1
    rw [b.orthonormal.norm_eq_one, one_pow]
  have hdim : ‖q 1‖ ^ 2 = Module.finrank ℂ Y := calc
    ‖q 1‖ ^ 2 = ∫ _ : K, ‖q 1‖ ^ 2 ∂ν := by simp
    _ = ∫ a, ∑ i, ‖(e.symm (b i)).val a‖ ^ 2 ∂ν := by simp_rw [hdiag]
    _ = ∑ i, ∫ a, ‖(e.symm (b i)).val a‖ ^ 2 ∂ν :=
      integral_finsetSum _ fun i _ ↦
        ((e.symm (b i)).val.continuous.norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    _ = _ := by simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  calc
    ‖f.val 1‖ ^ 2 = ‖q 1 (e f)‖ ^ 2 := by rw [hq, e.symm_apply_apply]
    _ ≤ (‖q 1‖ * ‖e f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ((q 1).le_opNorm _) 2
    _ = _ := by
      rw [mul_pow, hdim, ← e.finrank_eq]
      change (_ : ℝ) * ‖ContinuousMap.toLp 2 ν ℂ f.val‖ ^ 2 = _
      rw [continuousMap_toLp_norm_sq]

/-- A finite translation weight with value one at the identity cannot have
powers whose normalized Haar `L²` masses decrease faster than a reciprocal
polynomial. -/
theorem exists_pow_l2_mass_lower_bound (w : C(K, ℂ)) (hw : w ∈ finiteWeights (K := K)) (h1 : w 1 = 1) :
    ∃ d : ℕ, ∀ n : ℕ, 1 ≤ ((n : ℝ) + 1) ^ d * ∫ k, ‖(w ^ n) k‖ ^ 2 ∂ν := by
  obtain ⟨d, hd⟩ := exists_finrank_finiteWeightPowerSpan_le w hw
  refine ⟨d, fun n ↦ ?_⟩
  let V := finiteWeightPowerSpan w n
  let : FiniteDimensional ℂ V := (hd n).1
  let f : V := ⟨w ^ n, mem_finiteWeightPowerSpan w n⟩
  have h := norm_sq_eval_one_le_of_finite_translationSpace ν V
    (fun k y ↦ leftRegular_mem_finiteWeightPowerSpan w n k y.property) f
  have hdim : (Module.finrank ℂ V : ℝ) ≤ ((n : ℝ) + 1) ^ d := by exact_mod_cast (hd n).2
  have hn : 0 ≤ ∫ k, ‖(w ^ n) k‖ ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  have h₁ : 1 ≤ (Module.finrank ℂ V : ℝ) * ∫ k, ‖(w ^ n) k‖ ^ 2 ∂ν := by
    simpa only [f, ContinuousMap.pow_apply, h1, one_pow, norm_one] using h
  exact h₁.trans (mul_le_mul_of_nonneg_right hdim hn)

end Langlands.Archimedean
