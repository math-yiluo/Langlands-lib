import Langlands.Algebra.FullWittCovectorModule
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Order.Filter.Cofinite

noncomputable section
open Filter Module TensorProduct
namespace Langlands.WittCovector.Expansion

universe u
variable {ι : Type*} {k K A : Type u} [Field k] [Field K] [Algebra k K]
    [CommRing A] [Algebra k A] (b : Basis ι k K)

/-- Coefficients in a basis of the extending field, with values in the original algebra. -/
def coord (i : ι) : K ⊗[k] A →+ A :=
  ((b.baseChange A).coord i).toAddMonoidHom.comp (TensorProduct.comm k K A).toAddMonoidHom

theorem coord_tmul (i : ι) (x : K) (y : A) :
    coord b i (x ⊗ₜ[k] y) = b.repr x i • y := by
  change (b.baseChange A).repr (y ⊗ₜ[k] x) i = _
  rw [Basis.baseChange_repr_tmul]

theorem coord_sum {s : Finset ι} {i : ι} (hi : i ∈ s) (a : ι → A) :
    coord b i (∑ j ∈ s, b j ⊗ₜ[k] a j) = a i := by
  classical
  rw [map_sum, Finset.sum_eq_single_of_mem i hi]
  · simp [coord_tmul]
  · intro j _ hj
    simp [coord_tmul, hj]

theorem coord_finite (z : K ⊗[k] A) : ∀ᶠ i in cofinite, coord b i z = 0 := by
  apply eventually_cofinite.mpr
  exact ((b.baseChange A).repr (TensorProduct.comm k K A z)).support.finite_toSet.subset
    fun i hi => Finsupp.mem_support_iff.mpr hi

theorem sum_coord (z : K ⊗[k] A) :
    ∀ᶠ s : Finset ι in atTop, ∑ i ∈ s, b i ⊗ₜ[k] coord b i z = z := by
  classical
  filter_upwards [eventually_ge_atTop ((b.baseChange A).repr (TensorProduct.comm k K A z)).support] with s hs
  apply (TensorProduct.comm k K A).injective
  apply (b.baseChange A).repr.injective
  ext i
  change coord b i _ = coord b i z
  by_cases hi : i ∈ s
  · exact coord_sum b hi _
  · rw [map_sum, Finset.sum_eq_zero]
    · exact (not_ne_iff.mp fun h => hi (hs (Finsupp.mem_support_iff.mpr h))).symm
    · intro j hj
      simp [coord_tmul, show j ≠ i by rintro rfl; contradiction]

theorem coord_mem {I : Ideal A} {z : K ⊗[k] A}
    (hz : z ∈ I.map (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A)) (i : ι) :
    coord b i z ∈ I := by
  suffices h : ∀ w : K ⊗[k] A, coord b i (w * z) ∈ I by simpa using h 1
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    intro w
    refine TensorProduct.inductionOn w ?_ ?_
    · intro x y
      rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, coord_tmul, Algebra.smul_def]
      exact I.mul_mem_left _ (I.mul_mem_left _ ha)
    · intro x y hx hy; rw [add_mul, map_add]; exact I.add_mem hx hy
  | zero => simp
  | add x y _ _ hx hy => intro w; rw [mul_add, map_add]; exact I.add_mem (hx w) (hy w)
  | smul a x _ hx => intro w; rw [smul_eq_mul, ← mul_assoc]; exact hx _

private theorem twist (d : k ≃+* k) (e : K ≃+* K)
    (h : ∀ a, e (algebraMap k K a) = algebraMap k K (d a)) :
    ∃ c : Basis ι k K, ∀ i, c i = e (b i) := by
  have hi : LinearIndependent k (fun i => e (b i)) := by
    rw [linearIndependent_iff']
    intro s f hf i hi
    apply d.symm.injective
    rw [map_zero]
    refine linearIndependent_iff'.mp b.linearIndependent s (fun j => d.symm (f j)) ?_ i hi
    apply e.injective
    simpa only [map_sum, Algebra.smul_def, map_mul, h, RingEquiv.apply_symm_apply, map_zero] using
      (show ∑ j ∈ s, algebraMap k K (f j) * e (b j) = 0 by simpa only [Algebra.smul_def] using hf)
  have hs : ⊤ ≤ Submodule.span k (Set.range fun i => e (b i)) := by
    intro x _
    have he := congrArg e (b.linearCombination_repr (e.symm x))
    rw [RingEquiv.apply_symm_apply] at he
    change e (∑ i ∈ (b.repr (e.symm x)).support, b.repr (e.symm x) i • b i) = x at he
    rw [map_sum] at he
    rw [← he]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Algebra.smul_def, map_mul, h, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  exact ⟨Basis.mk hi hs, Basis.mk_apply hi hs⟩

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP K p] [PerfectRing K p]

theorem twistedBasis (n : ℕ) : ∃ c : Basis ι k K, ∀ i,
    c i = (inverseFrobeniusIter p K n (WittVector.teichmuller p (b i))).coeff 0 := by
  obtain ⟨c, hc⟩ := twist b (iterateFrobeniusEquiv k p n).symm
    (iterateFrobeniusEquiv K p n).symm (by
      intro a
      apply (iterateFrobeniusEquiv K p n).injective
      rw [RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_def, ← map_pow,
        ← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply])
  refine ⟨c, fun i => ?_⟩
  rw [hc, RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_def]
  clear hc c
  induction n with
  | zero => simp [inverseFrobeniusIter]
  | succ n ih =>
    rw [pow_succ', pow_mul, ← WittVector.coeff_frobenius_charP]
    simpa only [inverseFrobeniusIter, RingEquiv.trans_apply, ← WittVector.frobeniusEquiv_apply, RingEquiv.apply_symm_apply] using ih

variable [CharP (K ⊗[k] A) p]
include p in
theorem coord_nilpotent {z : K ⊗[k] A} (hz : IsNilpotent z) (i : ι) :
    IsNilpotent (coord b i z) := by
  classical
  obtain ⟨m, hm⟩ := hz
  let n := m
  have hn : m < p ^ n := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  obtain ⟨c, hc⟩ := twist b (iterateFrobeniusEquiv k p n) (iterateFrobeniusEquiv K p n)
    (by intro a; simp only [iterateFrobeniusEquiv_def, map_pow])
  obtain ⟨s, hs, hi⟩ := ((sum_coord b z).and (eventually_ge_atTop ({i} : Finset ι))).exists
  refine ⟨p ^ n, ?_⟩
  have h := congrArg (fun w : K ⊗[k] A => w ^ p ^ n) hs
  rw [sum_pow_char_pow, pow_eq_zero_of_le hn.le hm] at h
  simp only [Algebra.TensorProduct.tmul_pow, ← iterateFrobeniusEquiv_def K, ← hc] at h
  rw [← coord_sum c (show i ∈ s from hi (Finset.mem_singleton_self i))
    (fun j => coord b j z ^ p ^ n), h, map_zero]

end Langlands.WittCovector.Expansion
