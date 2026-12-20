import Langlands.CommutativeAlgebra.DerivationPower
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Evaluating the exponential of an algebra derivation at a point -/

noncomputable section

open Filter Topology
open scoped TensorProduct

namespace Langlands.Endoscopy.Weighted.LocalExp
open Langlands.Algebra.DerivationPower

variable {K C : Type*} [Field K] [CommRing C] [Algebra K C]
  (D : Derivation K C C) (ε : C →ₐ[K] K)

private theorem leibniz_iterate (a b : C) (n : ℕ) :
    (D.toLinearMap ^ n) (a*b) = ∑ ij ∈ Finset.antidiagonal n,
      n.choose ij.1 • ((D.toLinearMap ^ ij.1) a * (D.toLinearMap ^ ij.2) b) := by
  have h := Module.End.commute_pow_left_of_commute (comp_mul D) n
  rw [add_comm, (tensor_factors_commute D.toLinearMap).symm.add_pow'] at h
  have he := DFunLike.congr_fun h (a ⊗ₜ[K] b)
  simpa only [LinearMap.comp_apply, LinearMap.mul'_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.lTensor_pow, LinearMap.rTensor_pow,
    Module.End.mul_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, map_sum, map_nsmul] using he

section
variable [UniformSpace K] [IsUniformAddGroup K] [NonarchimedeanRing K] [T2Space K]

private theorem cauchy {f g : ℕ → K} (hf : Summable f) (hg : Summable g) :
    (∑' n, f n) * (∑' n, g n) = ∑' n : ℕ, ∑ i ∈ Finset.antidiagonal n, f i.1 * g i.2 :=
  hf.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg (hf.mul_of_nonarchimedean hg)

variable [CharZero K]

/-- The convergent divided powers evaluated at a character again give a character. -/
theorem exists_exp_character
    (hs : ∀ c, Summable fun n : ℕ => (n.factorial : K)⁻¹ * ε ((D.toLinearMap ^ n) c)) :
    ∃ e : C →ₐ[K] K, ∀ c, HasSum
      (fun n : ℕ => (n.factorial : K)⁻¹ * ε ((D.toLinearMap ^ n) c)) (e c) := by
  let e : C → K := fun c => ∑' n : ℕ, (n.factorial : K)⁻¹ * ε ((D.toLinearMap ^ n) c)
  have he (x : K) : e (algebraMap K C x) = x := by
    unfold e
    rw [tsum_eq_single 0]
    · simp [ε.commutes]
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [pow_succ, Module.End.mul_apply]
    simp
  have hm (a b : C) : e (a*b) = e a * e b := by
    unfold e
    rw [cauchy (hs a) (hs b)]
    refine tsum_congr fun n => ?_
    rw [leibniz_iterate, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [map_nsmul, nsmul_eq_mul, map_mul, ← Finset.mem_antidiagonal.mp hij,
      Nat.cast_add_choose, Finset.mem_antidiagonal.mp hij]
    field_simp [n.factorial_ne_zero]
  have ha (a b : C) : e (a+b) = e a + e b := by
    unfold e
    simp only [map_add, mul_add]
    exact (hs a).tsum_add (hs b)
  let e' : C →ₐ[K] K :=
    { toFun := e
      map_add' := ha
      map_zero' := by simpa using he 0
      map_mul' := hm
      map_one' := by simpa using he 1
      commutes' := he }
  exact ⟨e', fun c => (hs c).hasSum⟩

end

section
variable [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]

/-- A pointwise limit of difference quotients is a derivation at the limiting character. -/
theorem exists_limit_derivation (e : ℕ → C →ₐ[K] K) (t : ℕ → K)
    (ht : Tendsto t atTop (𝓝 0)) (hne : ∀ m, t m ≠ 0)
    (h : ∀ c, ∃ x, Tendsto (fun m => (t m)⁻¹ * (e m c - ε c)) atTop (𝓝 x)) :
    letI : Algebra C K := ε.toRingHom.toAlgebra
    letI : IsScalarTower K C K := IsScalarTower.of_algHom ε
    ∃ d : Derivation K C K, ∀ c,
      Tendsto (fun m => (t m)⁻¹ * (e m c - ε c)) atTop (𝓝 (d c)) := by
  choose d hd using h
  have he (c : C) : Tendsto (fun m => e m c) atTop (𝓝 (ε c)) := by
    simpa [← mul_assoc, hne] using (ht.mul (hd c)).add (tendsto_const_nhds (x := ε c))
  let : Algebra C K := ε.toRingHom.toAlgebra
  let : IsScalarTower K C K := IsScalarTower.of_algHom ε
  refine ⟨{ toFun := d
            map_add' := ?_
            map_smul' := ?_
            map_one_eq_zero' := ?_
            leibniz' := ?_ }, hd⟩
  · intro a b
    apply tendsto_nhds_unique (hd (a+b))
    refine ((hd a).add (hd b)).congr' (Eventually.of_forall fun m => ?_)
    simp only [map_add]
    ring
  · intro a b
    change d (a • b) = a * d b
    apply tendsto_nhds_unique (hd (a • b))
    refine ((hd b).const_mul a).congr' (Eventually.of_forall fun m => ?_)
    simp only [map_smul, smul_eq_mul]
    ring
  · exact tendsto_nhds_unique (hd 1) (by simp)
  · intro a b
    change d (a*b) = ε a * d b + ε b * d a
    apply tendsto_nhds_unique (hd (a*b))
    refine (((he a).mul (hd b)).add ((hd a).const_mul (ε b))).congr'
      (Eventually.of_forall fun m => ?_)
    simp only [map_mul]
    ring

end

end Langlands.Endoscopy.Weighted.LocalExp
