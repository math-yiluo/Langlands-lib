import Langlands.Algebra.RealAdjointParameters

/-! # The adjoint exponential displacement on a normalized subalgebra -/

noncomputable section

open Function NormedSpace
open scoped ContDiff

set_option autoImplicit false

namespace Langlands.Algebra

attribute [local instance] realLieAlgebraNorm realLieAlgebraNormedSpace

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  (N : LieSubalgebra ℝ L)

private local instance : CompleteSpace L := FiniteDimensional.complete ℝ L

local notation "P" => N.toSubmodule

variable {h : L} (hh : ∀ x ∈ N, ⁅h, x⁆ ∈ N)

/-- The adjoint action of an element normalizing a Lie subalgebra, restricted
to that subalgebra. -/
def realAdjointNormalizerAction : P →L[ℝ] P :=
  ((continuousRealLieAdjoint h).comp (P).subtypeL).codRestrict P (fun x ↦ hh x x.2)

@[simp]
theorem coe_realAdjointNormalizerAction_apply (x : P) :
    (realAdjointNormalizerAction N hh x : L) = ⁅h, (x : L)⁆ :=
  rfl

include hh in
private theorem adjoint_exponential_sub_mem (x : P) :
    exp (continuousRealLieAdjoint (x : L)) h - h ∈ N := by
  let A := continuousRealLieAdjoint (x : L)
  have hp (m : ℕ) : (A ^ (m + 1)) h ∈ N := by
    induction m with
    | zero =>
      rw [zero_add, pow_one]
      change ⁅(x : L), h⁆ ∈ N
      rw [← lie_skew]
      exact N.neg_mem (hh x x.2)
    | succ m hm =>
      rw [pow_succ']
      change ⁅(x : L), (A ^ (m + 1)) h⁆ ∈ N
      exact N.lie_mem x.2 hm
  have hs : HasSum (fun m : ℕ ↦ ((Nat.factorial m : ℝ)⁻¹) • (A ^ m) h) (exp A h) := by
    let e := ContinuousLinearMap.apply ℝ L h
    have he := (exp_series_hasSum_exp' (𝕂 := ℝ) A).map e e.continuous
    change HasSum (fun m : ℕ ↦ e (((Nat.factorial m : ℝ)⁻¹) • A ^ m)) (e (exp A)) at he
    simpa only [map_smul, e, ContinuousLinearMap.apply_apply] using he
  change exp A h - h ∈ N
  rw [← hs.tsum_eq, hs.summable.tsum_eq_zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_apply_eq_self,
    one_smul, add_sub_cancel_left]
  exact tsum_mem (Submodule.closed_of_finiteDimensional P) (fun m ↦ N.smul_mem _ (hp m))

/-- The displacement of the normalizing element \(h\) under an adjoint
exponential from the subalgebra. -/
def realAdjointExponentialDisplacement (x : P) : P :=
  ⟨exp (continuousRealLieAdjoint (x : L)) h - h, adjoint_exponential_sub_mem N hh x⟩

@[simp]
theorem coe_realAdjointExponentialDisplacement_apply (x : P) :
    (realAdjointExponentialDisplacement N hh x : L) =
      exp (continuousRealLieAdjoint (x : L)) h - h :=
  rfl

@[simp]
theorem realAdjointExponentialDisplacement_zero :
    realAdjointExponentialDisplacement N hh 0 = 0 := by
  apply Subtype.ext
  simp [one_apply_eq_self]

/-- The adjoint displacement is smooth and its differential at zero is
minus the restricted adjoint of the normalizing element. -/
theorem contDiff_hasFDerivAt_realAdjointExponentialDisplacement :
    ContDiff ℝ ∞ (realAdjointExponentialDisplacement N hh) ∧
      HasFDerivAt (realAdjointExponentialDisplacement N hh)
        (-realAdjointNormalizerAction N hh) 0 := by
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl P
  let p := ((P).projectionOnto Q hQ).toContinuousLinearMap
  have hp (x : P) : p (x : L) = x := (P).projectionOnto_apply_left hQ x
  let A := continuousRealLieAdjoint.comp (P).subtypeL
  let f (x : P) := exp (A x) h - h
  have hf : realAdjointExponentialDisplacement N hh = p ∘ f := by
    funext x
    exact (hp (realAdjointExponentialDisplacement N hh x)).symm
  rw [hf]
  constructor
  · have he : ContDiff ℝ ∞ (exp : (L →L[ℝ] L) → L →L[ℝ] L) :=
      contDiff_iff_contDiffAt.mpr fun x ↦ (exp_analytic (𝕂 := ℝ) x).contDiffAt
    exact p.contDiff.comp (((he.comp A.contDiff).clm_apply contDiff_const).sub contDiff_const)
  · let e := ContinuousLinearMap.apply ℝ L h
    have hexp : HasFDerivAt (exp : (L →L[ℝ] L) → L →L[ℝ] L)
        (1 : (L →L[ℝ] L) →L[ℝ] L →L[ℝ] L) (A 0) := by
      rw [map_zero]
      exact hasFDerivAt_exp_zero
    have hd := (e.hasFDerivAt.comp 0 (hexp.comp 0 A.hasFDerivAt)).sub_const h
    refine (p.hasFDerivAt.comp 0 hd).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro x
    change p ⁅(x : L), h⁆ = -realAdjointNormalizerAction N hh x
    rw [← lie_skew, map_neg]
    exact congrArg Neg.neg (hp (realAdjointNormalizerAction N hh x))

end Langlands.Algebra
