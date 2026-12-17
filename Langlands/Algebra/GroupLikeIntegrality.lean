import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Prime

/-! # Integrality of group-like elements across prime elements

Let `B` be a domain, `M` a flat `B`-module and `Δ : M → M ⊗[B] M` a `B`-linear map. If
`π ∈ B` is prime and `g ∈ M` satisfies `(π ^ n * c) • Δ g = g ⊗ g`, then `g` is divisible by
`π ^ n`, and the quotient `g'` satisfies `c • Δ g' = g' ⊗ g'`. Iterating over a finite product
of primes shows that an element which becomes group-like after inverting the product is
already integral. See the paired Markdown file for the proof outline. -/

noncomputable section

open TensorProduct

namespace Langlands.GroupLikeIntegrality

variable {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M]

/-- Over a flat module, if `m ⊗ m` is divisible by a prime `π` in `M ⊗[B] M`, then `m` is
divisible by `π` in `M`. -/
theorem exists_eq_smul_of_tmul_self_eq_smul [Module.Flat B M] {π : B} (hπ : Prime π)
    {m : M} {t : M ⊗[B] M} (h : m ⊗ₜ[B] m = π • t) : ∃ m' : M, m = π • m' := by
  classical
  set I : Ideal B := Ideal.span {π} with hI
  have : I.IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  let K := FractionRing (B ⧸ I)
  let ι : (B ⧸ I) →ₗ[B] K := (IsScalarTower.toAlgHom B (B ⧸ I) K).toLinearMap
  have hι : Function.Injective ι := IsFractionRing.injective (B ⧸ I) K
  let q : B →ₗ[B] B ⧸ I := (Ideal.Quotient.mkₐ B I).toLinearMap
  let μ : B →ₗ[B] B := LinearMap.toSpanSingleton B B π
  have hq : Function.Surjective q := Ideal.Quotient.mkₐ_surjective B I
  have hex : Function.Exact μ q := by
    intro y
    simp only [q, μ, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem, hI, Ideal.mem_span_singleton, Set.mem_range,
      LinearMap.toSpanSingleton_apply, smul_eq_mul]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, mul_comm _ _⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, mul_comm _ _⟩
  have hπK : algebraMap B K π = 0 := by
    rw [IsScalarTower.algebraMap_apply B (B ⧸ I) K, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self π), map_zero]
  let φ : M →ₗ[B] K ⊗[B] M :=
    (ι.rTensor M) ∘ₗ (q.rTensor M) ∘ₗ (TensorProduct.lid B M).symm.toLinearMap
  have hφ : φ m = 0 := by
    rw [← Module.forall_dual_apply_eq_zero_iff K (φ m)]
    intro f
    let g : M →ₗ[B] K := (f.restrictScalars B) ∘ₗ φ
    let L : M ⊗[B] M →ₗ[B] K := TensorProduct.lift ((LinearMap.mul B K).compl₁₂ g g)
    have h1 : L (m ⊗ₜ m) = g m * g m := by simp [L]
    have h2 : L (π • t) = 0 := by
      rw [map_smul, Algebra.smul_def, hπK, zero_mul]
    rw [h, h2] at h1
    exact mul_self_eq_zero.mp h1.symm
  have h3 : q.rTensor M (1 ⊗ₜ m) = 0 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap ι hι
    rw [map_zero]
    simpa [φ] using hφ
  obtain ⟨t', ht'⟩ := (rTensor_exact M hex hq (1 ⊗ₜ m)).mp h3
  refine ⟨TensorProduct.lid B M t', ?_⟩
  have key : ∀ s : B ⊗[B] M,
      TensorProduct.lid B M (μ.rTensor M s) = π • TensorProduct.lid B M s := by
    intro s
    induction s using TensorProduct.inductionOn with
    | tmul b n => simp [μ, mul_smul, smul_comm π b n]
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  rw [← key, ht']
  simp

/-- One prime: if `(π ^ n * c) • Δ g = g ⊗ g` on a flat module over a domain, then
`g = π ^ n • g'` with `c • Δ g' = g' ⊗ g'`. -/
theorem exists_eq_pow_smul [IsDomain B] [Module.Flat B M] {π : B} (hπ : Prime π)
    (Δ : M →ₗ[B] M ⊗[B] M) (c : B) (n : ℕ) {g : M}
    (h : (π ^ n * c) • Δ g = g ⊗ₜ[B] g) :
    ∃ g' : M, g = π ^ n • g' ∧ c • Δ g' = g' ⊗ₜ[B] g' := by
  induction n generalizing g with
  | zero => exact ⟨g, by simp, by simpa using h⟩
  | succ n ih =>
    have hreg : IsSMulRegular (M ⊗[B] M) π :=
      Module.Flat.isSMulRegular_of_isRegular (isRegular_iff_ne_zero.mpr hπ.ne_zero)
    obtain ⟨g₁, rfl⟩ := exists_eq_smul_of_tmul_self_eq_smul hπ
      (t := (π ^ n * c) • Δ g) (by rw [← h, smul_smul, pow_succ', mul_assoc])
    have h' : (π ^ n * c) • Δ g₁ = g₁ ⊗ₜ[B] g₁ := by
      apply hreg
      apply hreg
      change π • π • ((π ^ n * c) • Δ g₁) = π • π • (g₁ ⊗ₜ[B] g₁)
      rw [← tmul_smul, smul_tmul', ← h, map_smul]
      simp only [smul_smul]
      congr 1
      ring
    obtain ⟨g₂, rfl, hg₂⟩ := ih h'
    exact ⟨g₂, by rw [smul_smul, ← pow_succ'], hg₂⟩

/-- Finitely many primes: if `((∏ i ∈ s, p i) ^ n * c) • Δ g = g ⊗ g` with every `p i` prime,
then `g = (∏ i ∈ s, p i) ^ n • g'` with `c • Δ g' = g' ⊗ g'`. -/
theorem exists_eq_prod_pow_smul [IsDomain B] [Module.Flat B M] {ι : Type*}
    (Δ : M →ₗ[B] M ⊗[B] M) (s : Finset ι) (p : ι → B) (hp : ∀ i ∈ s, Prime (p i)) (n : ℕ) :
    ∀ (c : B) {g : M}, ((∏ i ∈ s, p i) ^ n * c) • Δ g = g ⊗ₜ[B] g →
      ∃ g' : M, g = (∏ i ∈ s, p i) ^ n • g' ∧ c • Δ g' = g' ⊗ₜ[B] g' := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro c g h
    exact ⟨g, by simp, by simpa using h⟩
  | insert a s ha ih =>
    intro c g h
    rw [Finset.prod_insert ha] at h ⊢
    obtain ⟨g₁, rfl, hg₁⟩ := exists_eq_pow_smul (hp a (Finset.mem_insert_self a s)) Δ
      ((∏ i ∈ s, p i) ^ n * c) n (by rw [← h, mul_pow, mul_assoc])
    obtain ⟨g₂, rfl, hg₂⟩ := ih (fun i hi => hp i (Finset.mem_insert_of_mem hi)) c hg₁
    exact ⟨g₂, by rw [smul_smul, mul_pow], hg₂⟩

end Langlands.GroupLikeIntegrality
