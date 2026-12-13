import Langlands.Algebra.NilpotentBinomialPower
import Langlands.Algebra.RealAdjointParameters
import Langlands.Analysis.OneParameterExponential
import Mathlib.Algebra.Lie.AdjointAction.Derivation
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # The nilpotent derivation of a real unipotent Lie automorphism -/

noncomputable section

open Finset Module NormedSpace Polynomial
open scoped Polynomial

set_option autoImplicit false

namespace Langlands.Algebra

attribute [local instance 100] LieRing.ofAssociativeRing

private def binomialPolynomial (i : ℕ) : ℝ[X] :=
  C (i.factorial : ℝ)⁻¹ * (descPochhammer ℤ i).map (Int.castRingHom ℝ)

private theorem eval_binomialPolynomial (s : ℝ) (i : ℕ) :
    (binomialPolynomial i).eval s = Ring.choose s i := by
  rw [binomialPolynomial, eval_mul, eval_C, eval_map, Ring.choose_eq_smul, smul_eq_mul,
    ← eval₂_smulOneHom_eq_smeval]
  rw [show (Int.castRingHom ℝ) = RingHom.smulOneHom from Subsingleton.elim _ _]

private theorem binomialPolynomial_zero : binomialPolynomial 0 = 1 := by
  simp [binomialPolynomial]

section Normed

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]

local notation "EndL" => L →L[ℝ] L

private def binomialGenerator (N : EndL) (d : ℕ) : EndL :=
  ∑ i ∈ range d, (binomialPolynomial i).derivative.eval 0 • N ^ i

private theorem hasDerivAt_nilpotentBinomialPower (N : EndL) (d : ℕ) (s : ℝ) :
    HasDerivAt (nilpotentBinomialPower N d)
      (∑ i ∈ range d, (binomialPolynomial i).derivative.eval s • N ^ i) s := by
  rw [show nilpotentBinomialPower N d = fun t : ℝ =>
    ∑ i ∈ range d, (binomialPolynomial i).eval t • N ^ i from
      funext fun t => by simp only [nilpotentBinomialPower_eq_sum, eval_binomialPolynomial]]
  exact HasDerivAt.fun_sum fun i _ => ((binomialPolynomial i).hasDerivAt s).smul_const (N ^ i)

private theorem isNilpotent_binomialGenerator {N : EndL} (hN : IsNilpotent N) (d : ℕ) :
    IsNilpotent (binomialGenerator N d) := by
  unfold binomialGenerator
  apply Commute.isNilpotent_sum
  · intro i _
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [binomialPolynomial_zero]
    · exact (hN.pow_of_pos hi.ne').smul _
  · intro i j _ _
    exact (((Commute.refl N).pow_pow i j).smul_left _).smul_right _

private theorem commute_binomialGenerator {N T : EndL} (h : Commute T N) (d : ℕ) :
    Commute T (binomialGenerator N d) :=
  Commute.sum_right _ _ _ fun i _ => (h.pow_right i).smul_right _

private theorem binomialGenerator_apply_eq_zero {N : EndL} {x : L} (h : N x = 0) (d : ℕ) :
    binomialGenerator N d x = 0 := by
  rw [binomialGenerator, _root_.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  cases i with
  | zero => simp [binomialPolynomial_zero]
  | succ i =>
    simp only [pow_succ, smul_apply, mul_apply_eq_comp, h, map_zero,
      smul_zero]

/-- A nilpotent continuous endomorphism has a finite exponential series
in the underlying algebra of linear endomorphisms. -/
theorem exp_toLinearMap_eq_sum_of_pow_eq_zero {D : EndL} {d : ℕ} (hD : D ^ d = 0) :
    (exp D).toLinearMap = ∑ i ∈ range d, (i.factorial : ℝ)⁻¹ • (D.toLinearMap ^ i) := by
  have h : exp D = ∑ i ∈ range d, (i.factorial : ℝ)⁻¹ • D ^ i := by
    rw [exp_eq_tsum ℝ]
    refine tsum_eq_sum fun i hi => ?_
    rw [pow_eq_zero_of_le (Nat.le_of_not_lt (mem_range.not.mp hi)) hD, smul_zero]
  rw [h, ContinuousLinearMap.toLinearMap_sum]
  refine sum_congr rfl fun i _ => ?_
  change (i.factorial : ℝ)⁻¹ • ContinuousLinearMap.toLinearMapRingHom (D ^ i) = _
  simp only [map_pow, ContinuousLinearMap.toLinearMapRingHom_apply]

end Normed

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

attribute [local instance] realLieAlgebraNorm realLieAlgebraNormedSpace

private local instance : CompleteSpace L := FiniteDimensional.complete ℝ L

local notation "EndL" => L →L[ℝ] L

private def unipotentDifference (u : L ≃ₗ⁅ℝ⁆ L) : EndL :=
  u.toLinearEquiv.toLinearMap.toContinuousLinearMap - 1

private theorem pow_unipotentDifference_eq_zero (u : L ≃ₗ⁅ℝ⁆ L) {d : ℕ}
    (hd : (u.toLinearEquiv.toLinearMap - 1 : End ℝ L) ^ d = 0) :
    unipotentDifference u ^ d = 0 := by
  apply ContinuousLinearMap.coe_injective
  change ContinuousLinearMap.toLinearMapRingHom (unipotentDifference u ^ d) = _
  rw [map_pow]
  exact hd

private theorem nilpotentBinomialPower_unipotentDifference_map_lie (u : L ≃ₗ⁅ℝ⁆ L)
    {d : ℕ} (hN : unipotentDifference u ^ d = 0) (s : ℝ) (x y : L) :
    nilpotentBinomialPower (unipotentDifference u) d s ⁅x, y⁆ =
      ⁅nilpotentBinomialPower (unipotentDifference u) d s x,
        nilpotentBinomialPower (unipotentDifference u) d s y⁆ := by
  let N := unipotentDifference u
  let F : ℝ → EndL := nilpotentBinomialPower N d
  let U := u.toLinearEquiv.toLinearMap.toContinuousLinearMap
  have hU : 1 + N = U := by
    change 1 + (U - 1) = U
    abel
  have hpow (m : ℕ) : (U ^ m) ⁅x, y⁆ = ⁅(U ^ m) x, (U ^ m) y⁆ := by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [pow_succ', mul_apply_eq_comp, ih]
      exact u.map_lie _ _
  have hNat (m : ℕ) : F (m : ℝ) ⁅x, y⁆ = ⁅F (m : ℝ) x, F (m : ℝ) y⁆ := by
    have hN' : N ^ d = 0 := hN
    rw [show F (m : ℝ) = U ^ m by
      change nilpotentBinomialPower N d (m : ℝ) = U ^ m
      rw [nilpotentBinomialPower_natCast hN', hU]]
    exact hpow m
  let b := Module.finBasis ℝ L
  apply b.repr.injective
  apply Finsupp.ext
  intro j
  let l := b.coord j
  let p := ∑ i ∈ range d, binomialPolynomial i * C (l ((N ^ i) ⁅x, y⁆))
  let q := ∑ i ∈ range d, ∑ k ∈ range d,
    binomialPolynomial i * (binomialPolynomial k * C (l ⁅(N ^ i) x, (N ^ k) y⁆))
  have hp (t : ℝ) : p.eval t = l (F t ⁅x, y⁆) := by
    simp only [p, F, eval_finsetSum, eval_mul, eval_C, eval_binomialPolynomial,
      nilpotentBinomialPower_eq_sum, _root_.sum_apply, smul_apply,
      map_sum, map_smul, smul_eq_mul]
  have hq (t : ℝ) : q.eval t = l ⁅F t x, F t y⁆ := by
    simp only [q, F, eval_finsetSum, eval_mul, eval_C, eval_binomialPolynomial,
      nilpotentBinomialPower_eq_sum, _root_.sum_apply, smul_apply,
      sum_lie_sum, smul_lie, lie_smul, map_sum, map_smul, smul_eq_mul, mul_left_comm]
  have heq : p = q := Polynomial.eq_of_infinite_eval_eq p q
    ((Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono (by
      rintro _ ⟨m, rfl⟩
      rw [Set.mem_ofPred_eq, hp, hq, hNat]))
  change l (F s ⁅x, y⁆) = l ⁅F s x, F s y⁆
  rw [← hp, ← hq, heq]

/-- The derivative at zero of the binomial powers of a unipotent Lie
automorphism, viewed as a Lie derivation. -/
def unipotentLieAutomorphismLog (u : L ≃ₗ⁅ℝ⁆ L)
    (hu : IsNilpotent (u.toLinearEquiv.toLinearMap - 1 : End ℝ L)) :
    LieDerivation ℝ L L := by
  let N := unipotentDifference u
  let d := hu.choose
  let D := binomialGenerator N d
  let F : ℝ → EndL := nilpotentBinomialPower N d
  have hN : N ^ d = 0 := pow_unipotentDifference_eq_zero u hu.choose_spec
  have hD : HasDerivAt F D 0 := hasDerivAt_nilpotentBinomialPower N d 0
  have hF₀ : F 0 = 1 := nilpotentBinomialPower_zero hN
  refine ⟨D.toLinearMap, fun x y => ?_⟩
  let br : L →L[ℝ] EndL := continuousRealLieAdjoint
  have heval (a : L) : HasDerivAt (fun t => F t a) (D a) 0 :=
    (ContinuousLinearMap.apply ℝ L a).hasFDerivAt.comp_hasDerivAt 0 hD
  have hbr := (br.hasFDerivAt.comp_hasDerivAt 0 (heval x)).clm_apply (heval y)
  change HasDerivAt (fun t => ⁅F t x, F t y⁆) (⁅D x, F 0 y⁆ + ⁅F 0 x, D y⁆) 0 at hbr
  rw [hF₀] at hbr
  change HasDerivAt (fun t => ⁅F t x, F t y⁆) (⁅D x, y⁆ + ⁅x, D y⁆) 0 at hbr
  have heq : (fun t => F t ⁅x, y⁆) = fun t => ⁅F t x, F t y⁆ :=
    funext fun t => nilpotentBinomialPower_unipotentDifference_map_lie u hN t x y
  rw [← heq] at hbr
  change D ⁅x, y⁆ = ⁅x, D y⁆ - ⁅y, D x⁆
  rw [sub_eq_add_neg, lie_skew, add_comm]
  exact (heval ⁅x, y⁆).unique hbr

theorem isNilpotent_unipotentLieAutomorphismLog (u : L ≃ₗ⁅ℝ⁆ L)
    (hu : IsNilpotent (u.toLinearEquiv.toLinearMap - 1 : End ℝ L)) :
    IsNilpotent (unipotentLieAutomorphismLog u hu).toLinearMap := by
  have hN : IsNilpotent (unipotentDifference u) :=
    ⟨hu.choose, pow_unipotentDifference_eq_zero u hu.choose_spec⟩
  exact (isNilpotent_binomialGenerator hN hu.choose).map ContinuousLinearMap.toLinearMapRingHom

theorem commute_unipotentLieAutomorphismLog (u : L ≃ₗ⁅ℝ⁆ L)
    (hu : IsNilpotent (u.toLinearEquiv.toLinearMap - 1 : End ℝ L)) {T : End ℝ L}
    (hT : Commute T u.toLinearEquiv.toLinearMap) :
    Commute T (unipotentLieAutomorphismLog u hu).toLinearMap := by
  have hc : Commute (LinearMap.toContinuousLinearMap T) (unipotentDifference u) := by
    apply ContinuousLinearMap.coe_injective
    exact (hT.sub_right (Commute.one_right _)).eq
  exact (commute_binomialGenerator hc hu.choose).map ContinuousLinearMap.toLinearMapRingHom

theorem unipotentLieAutomorphismLog_apply_eq_zero (u : L ≃ₗ⁅ℝ⁆ L)
    (hu : IsNilpotent (u.toLinearEquiv.toLinearMap - 1 : End ℝ L)) {x : L} (hx : u x = x) :
    unipotentLieAutomorphismLog u hu x = 0 :=
  binomialGenerator_apply_eq_zero (show u x - x = 0 from sub_eq_zero.mpr hx) hu.choose

theorem exp_sum_unipotentLieAutomorphismLog (u : L ≃ₗ⁅ℝ⁆ L)
    (hu : IsNilpotent (u.toLinearEquiv.toLinearMap - 1 : End ℝ L)) {m : ℕ}
    (hm : (unipotentLieAutomorphismLog u hu).toLinearMap ^ m = 0) :
    (∑ i ∈ range m, (i.factorial : ℝ)⁻¹ • (unipotentLieAutomorphismLog u hu).toLinearMap ^ i) =
      u.toLinearEquiv.toLinearMap := by
  let N := unipotentDifference u
  let d := hu.choose
  let D := binomialGenerator N d
  let F : ℝ → EndL := nilpotentBinomialPower N d
  have hN : N ^ d = 0 := pow_unipotentDifference_eq_zero u hu.choose_spec
  have hD : HasDerivAt F D 0 := hasDerivAt_nilpotentBinomialPower N d 0
  have hF : Continuous F :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_nilpotentBinomialPower N d t).continuousAt
  obtain ⟨A, hA, _⟩ := Langlands.Analysis.OneParameter.exists_exp_of_continuous_add_mul
    F hF (nilpotentBinomialPower_zero hN) (nilpotentBinomialPower_add hN)
  have hA' : HasDerivAt F A 0 := by
    rw [funext hA]
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) A 0
  have h₁ := hA 1
  change nilpotentBinomialPower N d (1 : ℝ) = _ at h₁
  rw [nilpotentBinomialPower_one hN, one_smul, hA'.unique hD] at h₁
  have hU : 1 + N = u.toLinearEquiv.toLinearMap.toContinuousLinearMap := by
    unfold N unipotentDifference
    abel
  have hm' : D ^ m = 0 := by
    apply ContinuousLinearMap.coe_injective
    change ContinuousLinearMap.toLinearMapRingHom (D ^ m) = _
    rw [map_pow]
    exact hm
  exact (exp_toLinearMap_eq_sum_of_pow_eq_zero hm').symm.trans
    (congrArg ContinuousLinearMap.toLinearMap (h₁.symm.trans hU))

end Langlands.Algebra
