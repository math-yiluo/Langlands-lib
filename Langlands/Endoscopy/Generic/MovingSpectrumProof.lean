import Langlands.Endoscopy.Generic.MovingSpectrum
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.RingTheory.TensorProduct.Basic

/-! # Passing a spectral bound to an invariant subspace of conjugation -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Polynomial
open scoped TensorProduct
universe f k m a

namespace MovingSpectrum

private theorem intertwine {K : Type*} [Field K] {B : Type*} [Ring B] [Algebra K B]
    {U V Z : B} (h : V * Z = Z * U) (p : K[X]) :
    aeval V p * Z = Z * aeval U p := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    exact Algebra.commutes _ _
  | add p q hp hq => rw [map_add, map_add, add_mul, hp, hq, mul_add]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul (aeval V), map_mul (aeval U), aeval_X, aeval_X, mul_assoc, h,
      ← mul_assoc, ih, mul_assoc]

private theorem ratio {K : Type*} [NormedField K] [IsUltrametricDist K] {z y : K}
    (hy : ‖y - 1‖ < ‖(2 : K)‖) (hz : ‖z * y - 1‖ < ‖(2 : K)‖) : ‖z - 1‖ < ‖(2 : K)‖ := by
  have h2 : ‖(2 : K)‖ ≤ ‖(1 : K)‖ := by
    simpa only [max_self, one_add_one_eq_two] using IsUltrametricDist.norm_add_le_max (1 : K) 1
  have hlt := lt_of_lt_of_le hy h2
  have hy' : ‖y‖ = 1 := by
    have hh := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne
    rwa [sub_add_cancel, max_eq_right hlt.le, norm_one] at hh
  have h := lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max (z * y - 1) (-(y - 1)))
    (max_lt hz (by rwa [norm_neg]))
  rwa [← sub_eq_add_neg, sub_sub_sub_cancel_right, ← sub_one_mul, norm_mul, hy', mul_one] at h

private theorem bound {K : Type*} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K]
    {B : Type*} [Ring B] [Algebra K B] (U Z : B) (z : K) (p : K[X])
    (hne : Z ≠ 0) (he : (z • U) * Z = Z * U) (hp : aeval U p = 0)
    (hs : ∀ y : K, aeval y p = 0 → ‖y - 1‖ < ‖(2 : K)‖) : ‖z - 1‖ < ‖(2 : K)‖ := by
  by_contra hz
  let r := p.comp (C z * X)
  have hc : IsCoprime p r := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).mpr
    intro y
    by_contra! h
    have h' : aeval (z * y) p = 0 := by simpa [r, aeval_comp] using h.2
    exact hz (ratio (hs y h.1) (hs (z*y) h'))
  have hr : aeval U r * Z = 0 := by
    rw [show aeval U r = aeval (z • U) p by simp [r, aeval_comp, Algebra.smul_def],
      intertwine he, hp, mul_zero]
  obtain ⟨s, t, hst⟩ := hc
  apply hne
  calc
    Z = aeval U (s * p + t * r) * Z := by rw [hst, map_one, one_mul]
    _ = 0 := by rw [map_add, map_mul, hp, mul_zero, zero_add, map_mul, mul_assoc, hr, mul_zero]

end MovingSpectrum

open MovingSpectrum in
theorem movingSpectrum : MovingSpectrumStatement.{f,k,m,a} := by
  intro F _ K _ _ _ _ M _ _ _ A _ _ i D u q hi hD hq hs z hz
  have hz' : Module.End.HasEigenvalue (D.baseChange K) z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, LinearMap.charpoly_baseChange,
      IsRoot.def, eval_map_algebraMap]
    exact hz
  obtain ⟨v, hv⟩ := hz'.exists_hasEigenvector
  let j : A →ₐ[F] K ⊗[F] A := Algebra.TensorProduct.includeRight
  let I := i.baseChange K
  have hne : I v ≠ 0 := by
    obtain ⟨p, hp⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
    have hp' : (p.baseChange K).comp I = LinearMap.id := by
      rw [show I = i.baseChange K by rfl, ← LinearMap.baseChange_comp, hp,
        LinearMap.baseChange_id]
    intro he
    apply hv.2
    simpa only [LinearMap.comp_apply, he, map_zero, LinearMap.id_apply] using
      (DFunLike.congr_fun hp' v).symm
  have h (w : K ⊗[F] M) : j u * I (D.baseChange K w) = I w * j u := by
    induction w using TensorProduct.inductionOn with
    | tmul c x =>
      simp only [I, j, Algebra.TensorProduct.includeRight_apply, LinearMap.baseChange_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hD]
    | add x y hx hy => rw [map_add, map_add, mul_add, hx, hy, map_add, add_mul]
  apply bound (j u) (I v) z (q.map (algebraMap F K)) hne
  · simpa only [hv.apply_eq_smul, map_smul, mul_smul_comm, smul_mul_assoc] using h v
  · rw [aeval_map_algebraMap, aeval_algHom_apply, hq, map_zero]
  · intro y hy
    rw [aeval_map_algebraMap] at hy
    exact hs y hy

end Langlands.Endoscopy.Generic
