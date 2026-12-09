import Langlands.LinearAlgebra.IsolatedTrace
import Mathlib.Algebra.Polynomial.Smeval
import Mathlib.LinearAlgebra.Charpoly.Basic

/-! # Polynomial isolation of traces -/

open scoped BigOperators Polynomial
open Polynomial

namespace Langlands.LinearAlgebra

private theorem trace_aeval_mul_of_range_le_maxGenEigenspace
    {R M : Type*} [Field R] [AddCommGroup M] [Module R M] [FiniteDimensional R M]
    (T Ψ : Module.End R M) (hc : Commute T Ψ) (μ : R) (p : R[X])
    (hp : ∀ x, aeval T p x ∈ T.maxGenEigenspace μ) :
    LinearMap.trace R M (aeval T p * Ψ) =
      p.eval μ * LinearMap.trace R (T.maxGenEigenspace μ)
        (Ψ.restrict (Module.End.mapsTo_maxGenEigenspace_of_comm hc μ)) := by
  let E := T.maxGenEigenspace μ
  have hT := T.mapsTo_maxGenEigenspace_of_comm (Commute.refl T) μ
  have hΨ := T.mapsTo_maxGenEigenspace_of_comm hc μ
  let t : Module.End R E := T.restrict hT
  let ψ : Module.End R E := Ψ.restrict hΨ
  let B : M →ₗ[R] E := (aeval T p * Ψ).codRestrict E fun x => hp (Ψ x)
  have hrestrict (x : E) : E.subtype (aeval t p x) = aeval T p (E.subtype x) := by
    simp only [aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
      map_smul, Submodule.subtype_apply]
    refine Finset.sum_congr rfl fun n _ => congrArg (p.coeff n • ·) ?_
    change (↑((T.restrict hT ^ n) x) : M) = (T ^ n) (x : M)
    rw [Module.End.pow_restrict n hT, LinearMap.coe_restrict_apply]
  have hB : B ∘ₗ E.subtype = aeval t p ∘ₗ ψ := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (hrestrict (ψ x)).symm
  have hcomm : Commute (aeval t p) ψ := by
    rw [aeval_eq_smeval]
    exact smeval_commute_left R p (LinearMap.restrict_commute hc hT hΨ)
  have hdiv : X - C μ ∣ p - C (p.eval μ) := by
    rw [dvd_iff_isRoot]
    simp [IsRoot]
  obtain ⟨q, hq⟩ := hdiv
  have hnil : IsNilpotent (aeval t p - algebraMap R (Module.End R E) (p.eval μ)) := by
    rw [← aeval_C (x := t), ← map_sub, hq, map_mul]
    apply ((Commute.all (X - C μ) q).map (aeval t)).isNilpotent_mul_right
    simpa only [map_sub, aeval_X, aeval_C] using
      (show IsNilpotent (t - algebraMap R (Module.End R E) μ) from
        T.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ)
  calc
    LinearMap.trace R M (aeval T p * Ψ) = LinearMap.trace R E (B ∘ₗ E.subtype) :=
      LinearMap.trace_comp_comm' B E.subtype
    _ = LinearMap.trace R E (ψ ∘ₗ aeval t p) := by
      rw [hB]
      exact congrArg (LinearMap.trace R E) hcomm.eq
    _ = _ := LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent _ hcomm.symm hnil

private theorem polynomialMomentsEq
    {R I : Type*} [Field R] [Fintype I] (ε : I → R)
    (V : I → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    (T Ψ : ∀ i, Module.End R (V i)) (Λ : Finset R) (a : R → R) (p : R[X])
    (h : ∀ m ∈ p.support,
      ∑ i, ε i * LinearMap.trace R (V i) (T i ^ m * Ψ i) = ∑ ν ∈ Λ, a ν * ν ^ m) :
    ∑ i, ε i * LinearMap.trace R (V i) (aeval (T i) p * Ψ i) =
      ∑ ν ∈ Λ, a ν * p.eval ν := by
  let L : R[X] →ₗ[R] R := ∑ i, ε i • (LinearMap.trace R (V i)).comp
    ((LinearMap.mulRight R (Ψ i)).comp (aeval (T i)).toLinearMap)
  let H : R[X] →ₗ[R] R := ∑ ν ∈ Λ, a ν • (aeval ν : R[X] →ₐ[R] R).toLinearMap
  suffices heq : L p = H p by
    simpa only [L, H, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, LinearMap.mulRight_apply, smul_eq_mul, coe_aeval_eq_eval]
      using heq
  conv_lhs => rw [p.as_sum_support]
  conv_rhs => rw [p.as_sum_support]
  simp only [map_sum, ← smul_X_eq_monomial, map_smul]
  refine Finset.sum_congr rfl fun m hm => congrArg (p.coeff m • ·) ?_
  simpa only [L, H, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, aeval_X_pow, LinearMap.mulRight_apply, smul_eq_mul] using h m hm

private theorem boundedWeightedTrace
    {R I : Type*} [Field R] [Fintype I] (ε : I → R)
    (V : I → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, FiniteDimensional R (V i)] (T Ψ : ∀ i, Module.End R (V i))
    (hc : ∀ i, Commute (T i) (Ψ i)) (Λ : Finset R) (a : R → R)
    {D : ℕ} (hD : D = ∑ i, Module.finrank R (V i))
    (h : ∀ m : ℕ, D < m → m ≤ 2 * D + Λ.card →
      ∑ i, ε i * LinearMap.trace R (V i) (T i ^ m * Ψ i) = ∑ ν ∈ Λ, a ν * ν ^ m)
    (μ : R) (hμ : μ ≠ 0) :
    letI := Classical.decEq R
    ∑ i, ε i * LinearMap.trace R ((T i).maxGenEigenspace μ)
      ((Ψ i).restrict (Module.End.mapsTo_maxGenEigenspace_of_comm (hc i) μ)) =
      if μ ∈ Λ then a μ else 0 := by
  classical
  let Q : R[X] := (∏ i, (T i).charpoly) * ∏ ν ∈ Λ, (X - C ν)
  have hmonic : Q.Monic :=
    (monic_prod_of_monic _ _ fun i _ => (T i).charpoly_monic).mul
      (monic_prod_of_monic _ _ fun ν _ => monic_X_sub_C ν)
  have hdeg : Q.natDegree = D + Λ.card := by
    dsimp [Q]
    rw [Monic.natDegree_mul, natDegree_prod_of_monic, hD]
    · simp [LinearMap.charpoly_natDegree]
    · exact fun i _ => (T i).charpoly_monic
    · exact monic_prod_of_monic _ _ fun i _ => (T i).charpoly_monic
    · exact monic_prod_of_monic _ _ fun ν _ => monic_X_sub_C ν
  have hQT (i : I) : aeval (T i) Q = 0 := by
    apply aeval_eq_zero_of_dvd_aeval_eq_zero _ (T i).aeval_self_charpoly
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  have hQeval (ν : R) (hν : ν ∈ Λ) : Q.eval ν = 0 := by
    apply dvd_iff_isRoot.mp
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hν) _
  obtain ⟨q, hQ, hq⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hmonic.ne_zero μ
  let k := Q.rootMultiplicity μ
  change Q = (X - C μ) ^ k * q at hQ
  have hqμ : q.eval μ ≠ 0 := fun hzero => hq (dvd_iff_isRoot.mpr hzero)
  let p := X ^ (D + 1) * q
  have hpQ : (X - C μ) ^ k * p = Q * X ^ (D + 1) := by
    change (X - C μ) ^ k * (X ^ (D + 1) * q) = Q * X ^ (D + 1)
    rw [mul_comm (X ^ (D + 1)) q, ← mul_assoc, ← hQ]
  have hpμ : p.eval μ ≠ 0 := by
    simp [p, hμ, hqμ]
  have hkill (i : I) : (T i - μ • 1) ^ k * aeval (T i) p = 0 := by
    have := congrArg (aeval (T i)) hpQ
    simpa only [map_mul, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      hQT, zero_mul] using this
  have hkillEval (ν : R) (hν : ν ∈ Λ) : (ν - μ) ^ k * p.eval ν = 0 := by
    have := congrArg (eval ν) hpQ
    simpa only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, hQeval ν hν, zero_mul] using this
  have hEvalOther (ν : R) (hν : ν ∈ Λ) (hne : ν ≠ μ) : p.eval ν = 0 :=
    (mul_eq_zero.mp (hkillEval ν hν)).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hne))
  have hL : ∑ i, ε i * LinearMap.trace R (V i) (aeval (T i) p * Ψ i) =
      ∑ ν ∈ Λ, a ν * p.eval ν := by
    by_cases hk : k = 0
    · have hT0 (i : I) : aeval (T i) p = 0 := by simpa [hk] using hkill i
      have hΛ0 (ν : R) (hν : ν ∈ Λ) : p.eval ν = 0 := by
        simpa [hk] using hkillEval ν hν
      simp [hT0]
      symm
      exact Finset.sum_eq_zero fun ν hν => by rw [hΛ0 ν hν, mul_zero]
    · have hqdeg : k + q.natDegree = D + Λ.card := by
        rw [← hdeg, hQ, (monic_X_sub_C μ |>.pow k).natDegree_mul' (by
          intro hzero; exact hqμ (by simp [hzero])), natDegree_pow, natDegree_X_sub_C, mul_one]
      have hpdeg : p.natDegree ≤ 2 * D + Λ.card := by
        dsimp [p]
        refine natDegree_mul_le.trans ?_
        rw [natDegree_X_pow]
        omega
      apply polynomialMomentsEq ε V T Ψ Λ a p
      intro m hm
      apply h m _ ((le_natDegree_of_mem_supp m hm).trans hpdeg)
      by_contra! hle
      have hn : ¬ D + 1 ≤ m := by omega
      exact (mem_support_iff.mp hm) (by simp [p, coeff_X_pow_mul', hn])
  have htrace (i : I) := trace_aeval_mul_of_range_le_maxGenEigenspace (T i) (Ψ i) (hc i) μ p
    (fun x => ((T i).mem_maxGenEigenspace μ _).mpr ⟨k, DFunLike.congr_fun (hkill i) x⟩)
  have hR : ∑ ν ∈ Λ, a ν * p.eval ν = p.eval μ * (if μ ∈ Λ then a μ else 0) := by
    by_cases hμΛ : μ ∈ Λ
    · simp only [hμΛ, ↓reduceIte]
      rw [Finset.sum_eq_single_of_mem μ hμΛ]
      · exact mul_comm _ _
      · intro ν hν hne
        rw [hEvalOther ν hν hne, mul_zero]
    · simp only [hμΛ, ↓reduceIte, mul_zero]
      exact Finset.sum_eq_zero fun ν hν => by
        rw [hEvalOther ν hν (fun heq => hμΛ (heq ▸ hν)), mul_zero]
  simp_rw [htrace, mul_left_comm (ε _), ← Finset.mul_sum, hR] at hL
  exact mul_left_cancel₀ hpμ hL

/-- The bounded graded isolated-trace lemma over any field. -/
theorem boundedGradedIsolatedTraceOverField : BoundedGradedIsolatedTraceOverFieldStatement := by
  classical
  intro R _ d V _ _ _ T Ψ hc Λ a _ h μ hμ
  have heq := boundedWeightedTrace (fun i : Fin d => (-1 : R) ^ i.val)
    V T Ψ hc Λ a rfl h μ hμ
  exact ⟨fun hmem => by simpa [hmem] using heq, fun hmem => by simpa [hmem] using heq⟩

/-- The graded isolated-trace lemma over any field. -/
theorem gradedIsolatedTraceOverField : GradedIsolatedTraceOverFieldStatement := by
  intro R _ d V _ _ _ T Ψ hc Λ a hΛ h
  exact boundedGradedIsolatedTraceOverField R d V T Ψ hc Λ a hΛ
    (fun m hlt _ => h m ((Nat.zero_le _).trans_lt hlt))

/-- The weighted isolated-trace vanishing over any field. -/
theorem weightedIsolatedTraceOverField : WeightedIsolatedTraceOverFieldStatement := by
  intro R _ I _ ε V _ _ _ T Ψ hc h μ hμ
  simpa using boundedWeightedTrace ε V T Ψ hc ∅ (fun _ => 0) rfl
    (fun m hlt _ => by simpa using h m ((Nat.zero_le _).trans_lt hlt)) μ hμ

/-- Weighted isolated traces over an algebraically closed field. -/
theorem weightedIsolatedTrace : WeightedIsolatedTraceStatement := by
  intro R _ _ I _ ε V _ _ _ T Ψ hc
  exact weightedIsolatedTraceOverField R I ε V T Ψ hc

/-- The graded isolated-trace lemma over an algebraically closed field. -/
theorem gradedIsolatedTrace : GradedIsolatedTraceStatement := by
  intro R _ _ d V _ _ _ T Ψ hc
  exact gradedIsolatedTraceOverField R d V T Ψ hc

/-- The bounded graded isolated-trace lemma over an algebraically closed field. -/
theorem boundedGradedIsolatedTrace : BoundedGradedIsolatedTraceStatement := by
  intro R _ _ d V _ _ _ T Ψ hc
  exact boundedGradedIsolatedTraceOverField R d V T Ψ hc

end Langlands.LinearAlgebra
