import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.TensorProduct.Basis

noncomputable section
open Module TensorProduct
namespace Langlands.WittCovector.Expansion

universe u
variable {ι : Type*} {k K : Type u} [Field k] [Field K] [Algebra k K]
    (b : Basis ι k K) (p : ℕ) [Fact p.Prime]
local notation "W" => WittVector p
local instance wittAlgebra : Algebra (W k) (W K) := (WittVector.map (algebraMap k K)).toAlgebra

variable {M : Type*} [AddCommGroup M] [Module (WittVector p k) M]

/-- Finite sums of simple tensors indexed by a field basis lifted by Teichmüller. -/
def teichTensor : (ι →₀ M) →ₗ[W k] W K ⊗[W k] M :=
  Finsupp.lsum (W k) fun i => TensorProduct.mk (W k) (W K) M (WittVector.teichmuller p (b i))

theorem teichTensor_apply (x : ι →₀ M) :
    teichTensor b p x = ∑ i ∈ x.support, WittVector.teichmuller p (b i) ⊗ₜ[W k] x i := rfl

variable [CharP K p] [PerfectRing K p]

private theorem expansion_mod_p (w : W K) :
    ∃ v : W K, w = (∑ i ∈ (b.repr (w.coeff 0)).support,
      WittVector.teichmuller p (b.repr (w.coeff 0) i) • WittVector.teichmuller p (b i)) +
      (p : W K) * v := by
  let a := b.repr (w.coeff 0)
  let t := ∑ i ∈ a.support, WittVector.teichmuller p (a i) • WittVector.teichmuller p (b i)
  suffices h : (p : W K) ∣ w - t by
    obtain ⟨v,hv⟩ := h
    exact ⟨v, by rw [← hv, add_sub_cancel]⟩
  rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_iff_coeff_zero_eq_zero]
  change WittVector.constantCoeff (w - t) = 0
  rw [map_sub, sub_eq_zero]
  dsimp only [t]
  rw [map_sum]
  have he : ∑ i ∈ a.support, a i • b i = w.coeff 0 := b.linearCombination_repr _
  refine he.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  change _ = (WittVector.map (algebraMap k K) (WittVector.teichmuller p (a i))).coeff 0 *
    (WittVector.teichmuller p (b i)).coeff 0
  rw [WittVector.map_coeff, WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]

/-- A module killed by a power of `p` needs only finite Teichmüller sums after base change. -/
theorem teichTensor_surjective (n : ℕ) (h : ∀ m : M, p ^ n • m = 0) :
    Function.Surjective (teichTensor b p (M := M)) := by
  let S := LinearMap.range (teichTensor b p (M := M))
  have aux (r : ℕ) (m : M) (hm : p ^ r • m = 0) (w : W K) : w ⊗ₜ[W k] m ∈ S := by
    induction r generalizing m w with
    | zero =>
      rw [pow_zero, one_smul] at hm
      rw [hm, tmul_zero]
      exact S.zero_mem
    | succ r ih =>
      rw [pow_succ, mul_smul] at hm
      obtain ⟨v,hv⟩ := expansion_mod_p b p w
      rw [hv, add_tmul, sum_tmul, ← nsmul_eq_mul, smul_tmul]
      refine S.add_mem (Submodule.sum_mem S fun i _ => ?_) (ih _ hm v)
      rw [smul_tmul]
      exact ⟨Finsupp.single i _, by rw [teichTensor, Finsupp.lsum_single]; rfl⟩
  intro z
  change z ∈ S
  induction z using TensorProduct.inductionOn with
  | tmul w m => exact aux n m (h m) w
  | add x y hx hy => exact S.add_mem hx hy

end Langlands.WittCovector.Expansion
