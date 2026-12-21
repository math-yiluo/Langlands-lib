import Langlands.Covering.KazhdanPatterson.KPPositiveTraceDecay
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-! # Finite support from summability at coprime powers -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Langlands.KazhdanPatterson
open Filter Finset NumberField IsCyclotomicExtension
open scoped Classical Topology

/-- Trace data of a finite order action, with no common bound on the
number of eigenvalues or their multiplicities. -/
def IsKPCyclotomicTrace (n : ℕ) (t : ℕ → ℂ) : Prop :=
  ∃ (s : Finset ℂ) (m : ℂ → ℕ), (∀ z ∈ s, z ^ n = 1) ∧
    ∀ k : ℕ, t k = ∑ z ∈ s, (m z : ℂ) * z ^ k

namespace IsKPCyclotomicTrace
variable {n : ℕ} {t : ℕ → ℂ}

/-- A finite-dimensional action whose `n`-th power is the identity yields
these data by counting roots of its characteristic polynomial. -/
theorem of_end {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : Module.End ℂ V) (hA : A ^ n = 1) :
    IsKPCyclotomicTrace n (fun k => LinearMap.trace ℂ V (A ^ k)) := by
  refine ⟨A.charpoly.roots.toFinset,A.charpoly.roots.count,?_,?_⟩
  · intro z hz
    have he := (Module.End.hasEigenvalue_iff_isRoot_charpoly A z).mpr
      ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp hz))
    obtain ⟨v,hv⟩ := he.exists_hasEigenvector
    have heq := hv.pow_apply n
    rw [hA,Module.End.one_apply] at heq
    exact smul_left_injective ℂ hv.2 (heq.symm.trans (one_smul ℂ v).symm)
  · intro k
    let b := Module.finBasis ℂ V
    dsimp only
    rw [LinearMap.trace_eq_matrix_trace ℂ b, ← LinearMap.toMatrix_pow,
      Automorphic.Unramified.trace_pow_eq_sum_roots_charpoly_pow, LinearMap.charpoly_toMatrix,
      sum_multiset_map_count]
    simp only [nsmul_eq_mul]

variable [NeZero n]

/-- A nonzero first trace has a coprime power with trace of norm at least
one. This uses a conjugate of a nonzero algebraic integer. -/
theorem exists_large (ht : IsKPCyclotomicTrace n t) (hne : t 1 ≠ 0) :
    ∃ k < n, k.Coprime n ∧ 1 ≤ ‖t k‖ := by
  obtain ⟨s,m,hs,he⟩ := ht
  let K := CyclotomicField n ℚ
  have : NeZero (n : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne n)⟩
  have : IsCyclotomicExtension {n} ℚ K := CyclotomicField.isCyclotomicExtension n ℚ
  let ζ := zeta n ℚ K
  have hζ : IsPrimitiveRoot ζ n := zeta_spec n ℚ K
  let ι : K →+* ℂ := (Classical.arbitrary (InfinitePlace K)).embedding
  have hi : IsPrimitiveRoot (ι ζ) n := hζ.map_of_injective ι.injective
  choose! e _ he' using fun z hz => hi.eq_pow_of_pow_eq_one (hs z hz)
  let a : K := ∑ z ∈ s, (m z : K) * ζ ^ (e z)
  have hval (σ : K →+* ℂ) (k : ℕ) (hk : ι ζ ^ k = σ ζ) : σ a = t k := by
    unfold a
    rw [he, map_sum]
    refine sum_congr rfl fun z hz => ?_
    rw [map_mul, map_natCast, map_pow, ← hk, ← pow_mul, Nat.mul_comm, pow_mul, he' z hz]
  have hn : a ≠ 0 := fun h => hne ((hval ι 1 (pow_one _)).symm.trans (by rw [h,map_zero]))
  have ha : IsIntegral ℤ a := IsIntegral.sum _ fun z _ =>
    (isIntegral_natCast _).mul ((hζ.isIntegral (NeZero.pos n)).pow _)
  obtain ⟨σ,hσ⟩ := exists_conjugate_one_le_norm (K := K) (α := ⟨a,ha⟩)
    (fun h => hn (congrArg (fun x : 𝓞 K => (x : K)) h))
  obtain ⟨k,hk,hcop,hpow⟩ := hi.isPrimitiveRoot_iff.mp (hζ.map_of_injective σ.injective)
  exact ⟨k,hk,hcop,by rw [← hval σ k hpow]; exact hσ⟩

/-- With nonzero coefficients bounded away from zero, summability on the
coprime powers forces only finitely many nonzero first traces with nonzero
coefficient. -/
theorem finite {I : Type*} {u : I → ℕ → ℂ} {c : I → ℂ} {b : ℝ} (hb : 0 < b)
    (hu : ∀ i, IsKPCyclotomicTrace n (u i)) (hc : ∀ i, c i ≠ 0 → b ≤ ‖c i‖)
    (hs : ∀ k < n, k.Coprime n → Summable (fun i => c i * u i k)) :
    {i | c i ≠ 0 ∧ u i 1 ≠ 0}.Finite := by
  let s := (range n).filter (fun k => k.Coprime n)
  have hsmall : ∀ᶠ i in cofinite, ∀ k ∈ s, ‖c i * u i k‖ < b := by
    apply (eventually_all_finset s).mpr
    intro k hk
    obtain ⟨hlt,hcop⟩ := mem_filter.mp hk
    exact (hs k (mem_range.mp hlt) hcop).norm.tendsto_cofinite_zero.eventually (gt_mem_nhds hb)
  refine (eventually_cofinite.mp hsmall).subset ?_
  rintro i ⟨hci,hi⟩ h
  obtain ⟨k,hk,hcop,hlarge⟩ := (hu i).exists_large hi
  apply (h k (mem_filter.mpr ⟨mem_range.mpr hk,hcop⟩)).not_ge
  rw [norm_mul]
  exact (hc i hci).trans (le_mul_of_one_le_right (norm_nonneg _) hlarge)

/-- The common scalar need only be nonzero. Rescaling each power by the
same factor across all indices preserves summability. -/
theorem finite_of_scalar_pow {I : Type*} {V : I → Type} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (A : ∀ i, Module.End ℂ (V i)) {z : ℂ} (hz : z ≠ 0) (ha : ∀ i, A i ^ n = z • 1)
    {c : I → ℂ} {b : ℝ} (hb : 0 < b) (hc : ∀ i, c i ≠ 0 → b ≤ ‖c i‖)
    (hs : ∀ k < n, k.Coprime n → Summable (fun i => c i * LinearMap.trace ℂ (V i) (A i ^ k))) :
    {i | c i ≠ 0 ∧ LinearMap.trace ℂ (V i) (A i) ≠ 0}.Finite := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq z (NeZero.pos n)
  have hw₀ : w ≠ 0 := fun h => hz (hw.symm.trans (by rw [h,zero_pow (NeZero.ne n)]))
  have hA (i : I) : (w⁻¹ • A i) ^ n = 1 := by
    rw [smul_pow,inv_pow,hw,ha,smul_smul,inv_mul_cancel₀ hz,one_smul]
  have hs' (k : ℕ) (hk : k < n) (hcop : k.Coprime n) :
      Summable (fun i => c i * LinearMap.trace ℂ (V i) ((w⁻¹ • A i) ^ k)) := by
    refine ((hs k hk hcop).mul_left (w⁻¹ ^ k)).congr fun i => ?_
    rw [smul_pow,map_smul,smul_eq_mul,mul_left_comm]
  have hf := finite hb (fun i => of_end _ (hA i)) hc hs'
  refine hf.subset ?_
  rintro i ⟨hci,hi⟩
  refine ⟨hci,?_⟩
  simpa only [pow_one,map_smul,smul_eq_mul] using mul_ne_zero (inv_ne_zero hw₀) hi

end IsKPCyclotomicTrace
end Langlands.KazhdanPatterson
