import Langlands.Covering.KazhdanPatterson.KPFixedCentreCyclotomicTrace
import Mathlib.RingTheory.Trace.Basic

/-! # Simultaneous integral tests from periodic traces -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Langlands.KazhdanPatterson.IsKPCyclotomicTrace
open Finset IsCyclotomicExtension
open scoped Classical

variable {n : ℕ}

/-- The values of one periodic trace at the exponents of the embeddings
are the images of a single algebraic integer. -/
private theorem integral_model {K : Type} [Field K] [Algebra ℚ K] {ζ : K}
    (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (ι : K →ₐ[ℚ] ℂ)
    {t : ℕ → ℂ} (ht : IsKPCyclotomicTrace n t) :
    ∃ a : K, IsIntegral ℤ a ∧ ∀ (σ : K →ₐ[ℚ] ℂ) (k : ℕ), ι ζ ^ k = σ ζ → σ a = t k := by
  obtain ⟨s,m,hs,he⟩ := ht
  have hi : IsPrimitiveRoot (ι ζ) n := hζ.map_of_injective ι.injective
  have : NeZero n := ⟨hn.ne'⟩
  choose! e _ he' using fun z hz => hi.eq_pow_of_pow_eq_one (hs z hz)
  refine ⟨∑ z ∈ s, (m z : K) * ζ ^ e z, IsIntegral.sum _ fun z _ =>
    (isIntegral_natCast _).mul ((hζ.isIntegral hn).pow _), ?_⟩
  intro σ k hk
  rw [he, map_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [map_mul, map_natCast, map_pow, ← hk, ← pow_mul, Nat.mul_comm, pow_mul, he' z hz]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Finite Fourier projection on the coordinate of the chosen root. -/
private theorem project {S : Type*} [Fintype S] (ι : S) (z : S → ℂ)
    (hz : Function.Injective z) (hp : ∀ σ, z σ ^ n = 1) (h0 : z ι ≠ 0) (v : S → V) :
    ∑ j ∈ range n, ((z ι)⁻¹ ^ j) • (∑ σ, z σ ^ j • v σ) = (n : ℂ) • v ι := by
  simp_rw [Finset.smul_sum, smul_smul, ← mul_pow]
  rw [sum_comm]
  simp_rw [← Finset.sum_smul]
  rw [sum_eq_single ι]
  · simp [h0]
  · intro σ _ hσ
    have hne : (z ι)⁻¹ * z σ ≠ 1 := fun h => hσ (hz ((inv_mul_eq_one₀ h0).mp h).symm)
    rw [geom_sum_eq hne, mul_pow, inv_pow, hp, hp]
    simp
  · simp

/-- If all the linear functionals see periodic traces along a sequence
of vectors, its first vector is spanned by combinations of coprime powers
on which every one of the functionals takes an integer value. -/
theorem mem_integral_span {I : Type*} (hn : 1 < n) (f : ℕ → V) (χ : I → V →ₗ[ℂ] ℂ)
    (ht : ∀ i, IsKPCyclotomicTrace n (fun k => χ i (f k))) :
    f 1 ∈ Submodule.span ℂ {x | x ∈ Submodule.span ℂ {y | ∃ k < n, k.Coprime n ∧ y = f k} ∧
      ∀ i, ∃ m : ℤ, χ i x = m} := by
  have hn' : 0 < n := lt_trans Nat.zero_lt_one hn
  have : NeZero n := ⟨hn'.ne'⟩
  have : NeZero (n : ℚ) := ⟨Nat.cast_ne_zero.mpr hn'.ne'⟩
  let K := CyclotomicField n ℚ
  have : IsCyclotomicExtension {n} ℚ K := CyclotomicField.isCyclotomicExtension n ℚ
  let ζ := zeta n ℚ K
  have hζ : IsPrimitiveRoot ζ n := zeta_spec n ℚ K
  let ι : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hi : IsPrimitiveRoot (ι ζ) n := hζ.map_of_injective ι.injective
  choose k hlt hcop hk using fun σ : K →ₐ[ℚ] ℂ =>
    hi.isPrimitiveRoot_iff.mp (hζ.map_of_injective σ.injective)
  have hk1 : k ι = 1 := hi.pow_inj (hlt ι) hn ((hk ι).trans (pow_one _).symm)
  have hinj : Function.Injective (fun σ : K →ₐ[ℚ] ℂ => σ ζ) := by
    intro σ τ h
    apply (hζ.powerBasis ℚ).algHom_ext
    rwa [IsPrimitiveRoot.powerBasis_gen]
  have hproj := project ι _ hinj (fun σ => (hζ.map_of_injective σ.injective).pow_eq_one)
    (hi.ne_zero hn'.ne') (fun σ => f (k σ))
  rw [hk1] at hproj
  apply (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℂ) |>.mpr hn'.ne')).mp
  rw [← hproj]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨?_,?_⟩)
  · exact Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ <|
      Submodule.subset_span ⟨k σ, hlt σ, hcop σ, rfl⟩
  intro i
  obtain ⟨a,ha,he⟩ := integral_model hn' hζ ι (ht i)
  have htr : IsIntegral ℤ (Algebra.trace ℚ K (ζ ^ j * a)) :=
    Algebra.isIntegral_trace (((hζ.isIntegral hn').pow _).mul ha)
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp htr
  refine ⟨m,?_⟩
  calc
    _ = ∑ σ : K →ₐ[ℚ] ℂ, σ (ζ ^ j * a) := by
      rw [map_sum]
      refine sum_congr rfl fun σ _ => ?_
      rw [map_smul, smul_eq_mul, map_mul, map_pow, he σ _ (hk σ)]
    _ = _ := by rw [← trace_eq_sum_embeddings ℂ, ← hm]; simp

end Langlands.KazhdanPatterson.IsKPCyclotomicTrace
