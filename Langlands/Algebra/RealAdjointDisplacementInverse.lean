import Langlands.Algebra.RealAdjointExponentialDisplacement
import Langlands.Analysis.ContractingEquivariantInverse

/-! # Contracting adjoint flows and the displacement inverse -/

noncomputable section

open Filter Module NormedSpace
open scoped ContDiff Topology

set_option autoImplicit false

namespace Langlands.Algebra

private theorem map_exp_apply_of_intertwines
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (J : E →L[ℝ] F) (A : E →L[ℝ] E) (B : F →L[ℝ] F)
    (h : ∀ x, J (A x) = B (J x)) (x : E) :
    J (exp A x) = exp B (J x) := by
  have hp (m : ℕ) : J ((A ^ m) x) = (B ^ m) (J x) := by
    induction m with
    | zero => simp [one_apply_eq_self]
    | succ m hm =>
      rw [pow_succ', pow_succ']
      change J (A ((A ^ m) x)) = B ((B ^ m) (J x))
      rw [h, hm]
  let e := J.comp (ContinuousLinearMap.apply ℝ E x)
  let j := ContinuousLinearMap.apply ℝ F (J x)
  have he := (exp_series_hasSum_exp' (𝕂 := ℝ) A).map e e.continuous
  have hj := (exp_series_hasSum_exp' (𝕂 := ℝ) B).map j j.continuous
  have hterms :
      (fun m : ℕ ↦ e (((Nat.factorial m : ℝ)⁻¹) • A ^ m)) =
        fun m : ℕ ↦ j (((Nat.factorial m : ℝ)⁻¹) • B ^ m) := by
    funext m
    simp only [map_smul, e, j, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, hp]
  change HasSum (fun m : ℕ ↦ e (((Nat.factorial m : ℝ)⁻¹) • A ^ m)) (J (exp A x)) at he
  rw [hterms] at he
  exact he.unique hj

private theorem exp_apply_eigenvector
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : E →L[ℝ] E} {c : ℝ} {v : E} (h : A v = c • v) :
    exp A v = Real.exp c • v := by
  have hp (m : ℕ) : (A ^ m) v = c ^ m • v := by
    induction m with
    | zero => simp [one_apply_eq_self]
    | succ m hm =>
      rw [pow_succ', pow_succ']
      change A ((A ^ m) v) = (c * c ^ m) • v
      rw [hm, map_smul, h, smul_smul, mul_comm]
  let e := ContinuousLinearMap.apply ℝ E v
  let j := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have he := (exp_series_hasSum_exp' (𝕂 := ℝ) A).map e e.continuous
  have hj := (exp_series_hasSum_exp' (𝕂 := ℝ) c).map j j.continuous
  have hterms :
      (fun m : ℕ ↦ e (((Nat.factorial m : ℝ)⁻¹) • A ^ m)) =
        fun m : ℕ ↦ j (((Nat.factorial m : ℝ)⁻¹) • c ^ m) := by
    funext m
    simp only [map_smul, hp, e, j, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
  change HasSum (fun m : ℕ ↦ e (((Nat.factorial m : ℝ)⁻¹) • A ^ m)) (exp A v) at he
  rw [hterms] at he
  rw [Real.exp_eq_exp_ℝ]
  exact he.unique hj

attribute [local instance 50] realLieAlgebraNorm realLieAlgebraNormedSpace

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  (N : LieSubalgebra ℝ L)

private local instance : CompleteSpace L := FiniteDimensional.complete ℝ L
private local instance (N : LieSubalgebra ℝ L) : CompleteSpace N.toSubmodule :=
  FiniteDimensional.complete ℝ _

local notation "P" => N.toSubmodule

variable {a h : L} (ha : ∀ x ∈ N, ⁅a, x⁆ ∈ N) (hh : ∀ x ∈ N, ⁅h, x⁆ ∈ N)

include ha in
private theorem exp_normalizer_mem (t : ℝ) (x : P) :
    exp (t • continuousRealLieAdjoint a) (x : L) ∈ N := by
  let A := t • continuousRealLieAdjoint a
  have hp (m : ℕ) : (A ^ m) (x : L) ∈ N := by
    induction m with
    | zero => simp [one_apply_eq_self]
    | succ m hm =>
      rw [pow_succ']
      exact N.smul_mem t (ha _ hm)
  let e := ContinuousLinearMap.apply ℝ L (x : L)
  have he := (exp_series_hasSum_exp' (𝕂 := ℝ) A).map e e.continuous
  change HasSum (fun m : ℕ ↦ e (((Nat.factorial m : ℝ)⁻¹) • A ^ m)) (exp A (x : L)) at he
  change exp A (x : L) ∈ N
  rw [← he.tsum_eq]
  apply tsum_mem (Submodule.closed_of_finiteDimensional P)
  intro m
  rw [map_smul]
  exact N.smul_mem _ (hp m)

private def realAdjointNormalizerFlowCLM (t : ℝ) : P →L[ℝ] P :=
  ((exp (t • continuousRealLieAdjoint a)).comp (P).subtypeL).codRestrict P
    (exp_normalizer_mem N ha t)

private theorem realAdjointNormalizerFlowCLM_neg_left_inv (t : ℝ) (x : P) :
    realAdjointNormalizerFlowCLM N ha (-t) (realAdjointNormalizerFlowCLM N ha t x) = x := by
  apply Subtype.ext
  let A := continuousRealLieAdjoint a
  change (exp (-t • A) * exp (t • A)) (x : L) = x
  have hball (s : ℝ) : s • A ∈ Metric.eball (0 : L →L[ℝ] L)
      (expSeries ℝ (L →L[ℝ] L)).radius :=
    (expSeries_radius_eq_top ℝ (L →L[ℝ] L)).symm ▸ edist_lt_top _ _
  rw [← exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
    (((Commute.refl A).smul_left (-t)).smul_right t) (hball (-t)) (hball t),
    ← add_smul, neg_add_cancel, zero_smul, exp_zero, one_apply_eq_self]

/-- The exponential flow of the restricted adjoint endomorphism of a
normalizing element. -/
def realAdjointNormalizerFlow (t : ℝ) : P ≃L[ℝ] P where
  toLinearEquiv :=
    { (realAdjointNormalizerFlowCLM N ha t).toLinearMap with
      invFun := realAdjointNormalizerFlowCLM N ha (-t)
      left_inv := realAdjointNormalizerFlowCLM_neg_left_inv N ha t
      right_inv := fun x ↦ by
        change realAdjointNormalizerFlowCLM N ha t (realAdjointNormalizerFlowCLM N ha (-t) x) = x
        simpa only [neg_neg] using realAdjointNormalizerFlowCLM_neg_left_inv N ha (-t) x }
  continuous_toFun := (realAdjointNormalizerFlowCLM N ha t).continuous
  continuous_invFun := (realAdjointNormalizerFlowCLM N ha (-t)).continuous

theorem coe_realAdjointNormalizerFlow_apply (t : ℝ) (x : P) :
    (realAdjointNormalizerFlow N ha t x : L) = exp (t • continuousRealLieAdjoint a) x :=
  rfl

/-- A normalizer with positive real eigenvalues on the subalgebra gives a
contracting flow in the negative time direction. -/
theorem tendsto_realAdjointNormalizerFlow_neg
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ P) (c : ι → ℝ)
    (hc : ∀ i, 0 < c i)
    (hb : ∀ i, realAdjointNormalizerAction N ha (b i) = c i • b i) (x : P) :
    Tendsto (fun t : ℝ ↦ realAdjointNormalizerFlow N ha (-t) x) atTop (𝓝 0) := by
  have he (t : ℝ) (i : ι) :
      realAdjointNormalizerFlow N ha (-t) (b i) = Real.exp (-c i * t) • b i := by
    apply Subtype.ext
    rw [coe_realAdjointNormalizerFlow_apply, Submodule.coe_smul]
    apply exp_apply_eigenvector
    have hbi := congrArg (fun y : P ↦ (y : L)) (hb i)
    change ⁅a, (b i : L)⁆ = c i • (b i : L) at hbi
    simp only [smul_apply, continuousRealLieAdjoint_apply, hbi, smul_smul]
    congr 1
    ring
  have hx (t : ℝ) : realAdjointNormalizerFlow N ha (-t) x =
      ∑ i, b.repr x i • (Real.exp (-c i * t) • b i) := by
    calc
      _ = realAdjointNormalizerFlow N ha (-t) (∑ i, b.repr x i • b i) := by rw [b.sum_repr]
      _ = _ := by simp only [map_sum, map_smul, he]
  have ht (i : ι) : Tendsto (fun t : ℝ ↦ Real.exp (-c i * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (hc i)))
  simp_rw [hx]
  simpa only [zero_smul, smul_zero, Finset.sum_const_zero] using
    (tendsto_finsetSum Finset.univ fun i _ ↦ ((ht i).smul_const (b i)).const_smul (b.repr x i))

theorem realAdjointExponentialDisplacement_normalizerFlow
    (hah : ⁅a, h⁆ = 0) (t : ℝ) (x : P) :
    realAdjointExponentialDisplacement N hh (realAdjointNormalizerFlow N ha t x) =
      realAdjointNormalizerFlow N ha t (realAdjointExponentialDisplacement N hh x) := by
  let A := exp (t • continuousRealLieAdjoint a)
  have hfix : A h = h := by
    have h₀ : (t • continuousRealLieAdjoint a) h = (0 : ℝ) • h := by
      simp [hah]
    simpa [A] using exp_apply_eigenvector h₀
  have hExp := map_exp_apply_of_intertwines A (continuousRealLieAdjoint (x : L))
    (continuousRealLieAdjoint (A (x : L)))
    (fun z ↦ exp_continuousRealLieAdjoint_map_lie a (x : L) z t) h
  apply Subtype.ext
  rw [coe_realAdjointExponentialDisplacement_apply, coe_realAdjointNormalizerFlow_apply,
    coe_realAdjointNormalizerFlow_apply, coe_realAdjointExponentialDisplacement_apply]
  change exp (continuousRealLieAdjoint (A (x : L))) h - h =
    A (exp (continuousRealLieAdjoint (x : L)) h - h)
  rw [map_sub, hExp, hfix]

/-- If the normalizing element has invertible restricted adjoint and commutes
with a normalizer whose adjoint has positive real eigenvalues, the
displacement on the subalgebra has a global smooth inverse. -/
theorem exists_homeomorph_realAdjointExponentialDisplacement
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ P) (c : ι → ℝ)
    (hc : ∀ i, 0 < c i)
    (hb : ∀ i, realAdjointNormalizerAction N ha (b i) = c i • b i)
    (hah : ⁅a, h⁆ = 0)
    (hInv : IsUnit (realAdjointNormalizerAction N hh)) :
    ∃ e : P ≃ₜ P, ⇑e = realAdjointExponentialDisplacement N hh ∧ ContDiff ℝ ∞ e.symm := by
  let g (t : ℝ) := realAdjointNormalizerFlow N ha (-t)
  have hlim := tendsto_realAdjointNormalizerFlow_neg N ha b c hc hb
  have hEq : Langlands.Analysis.IsEquivariantUnderContractions atTop g g
      (realAdjointExponentialDisplacement N hh) :=
    ⟨hlim, hlim, fun t x ↦ realAdjointExponentialDisplacement_normalizerFlow N ha hh hah (-t) x⟩
  let J := ContinuousLinearEquiv.unitsEquiv ℝ P (-hInv.unit)
  have hJ : (J : P →L[ℝ] P) = -realAdjointNormalizerAction N hh := by
    apply ContinuousLinearMap.ext
    intro x
    change (-(hInv.unit : P →L[ℝ] P)) x = (-realAdjointNormalizerAction N hh) x
    rw [hInv.unit_spec]
  obtain ⟨hF, hF'⟩ := contDiff_hasFDerivAt_realAdjointExponentialDisplacement N hh
  exact Langlands.Analysis.exists_homeomorph_of_equivariantUnderContractions hEq hF
    (realAdjointExponentialDisplacement_zero N hh) J (hJ.symm ▸ hF')

end Langlands.Algebra
