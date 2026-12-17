import Langlands.Ngo.Local.TameBranchReduction

/-! # Residue of character values on a tame branch -/

noncomputable section

namespace Langlands.Ngo.Local

open scoped TensorProduct
open GroupScheme Langlands.LocalField.TameLaurent PowerSeries

universe u v w

private theorem reduce_tensor {R B K : Type u} [CommRing R] [CommRing B]
    [CommRing K] [Algebra R B] [Algebra R K] (p : B →ₐ[R] K) (z : B ⊗[R] R) :
    branchPoint p K (Algebra.TensorProduct.lTensor (S := B) B (Algebra.ofId R K) z) =
      p (Algebra.TensorProduct.rid R R B z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b a => simp [Algebra.TensorProduct.lTensor, Algebra.smul_def, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

section

variable {K : Type u} {L : Type v} [Field K] [Field L]
  [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
  [IsScalarTower (PowerSeries K) (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L]
  (c : Coordinates K L)

private theorem branch_integer_base (t : PowerSeries K) :
    c.integerEquiv (algebraMap (PowerSeries K) (integralClosure (PowerSeries K) L) t) =
      expand (Module.finrank (LaurentSeries K) L) Module.finrank_pos.ne' t := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [← LaurentSeries.coe_algebraMap, c.integer_map]
  exact c.base_map t

private theorem branch_residue_unique :
    letI := (constantCoeff : PowerSeries K →+* K).toAlgebra
    ∀ (s : integralClosure (PowerSeries K) L →ₐ[PowerSeries K] K) b,
      s b = constantCoeff (c.integerEquiv b) := by
  let _ := (constantCoeff : PowerSeries K →+* K).toAlgebra
  intro s b
  let P := s.toRingHom.comp c.integerEquiv.symm.toRingHom
  have hp (t : PowerSeries K) :
      P (expand (Module.finrank (LaurentSeries K) L) Module.finrank_pos.ne' t) =
        constantCoeff t := by
    rw [← branch_integer_base c]
    change s (c.integerEquiv.symm (c.integerEquiv
      (algebraMap (PowerSeries K) (integralClosure (PowerSeries K) L) t))) = _
    rw [RingEquiv.symm_apply_apply]
    exact s.commutes t
  have hx : P X = 0 := by
    have h := hp X
    rw [expand_X, map_pow, constantCoeff_X] at h
    exact eq_zero_of_pow_eq_zero h
  have hc (k : K) : P (C k) = k := by simpa only [expand_C, constantCoeff_C] using hp (C k)
  have ht (t : PowerSeries K) : P t = constantCoeff t := by
    conv => lhs; rw [eq_X_mul_shift_add_const t]
    rw [map_add, map_mul, hx, zero_mul, zero_add, hc]
  rw [← ht]
  change _ = s (c.integerEquiv.symm (c.integerEquiv b))
  rw [RingEquiv.symm_apply_apply]

end

set_option maxHeartbeats 600000 in
theorem tameBranchReduction : TameBranchReductionStatement.{u,v,w} := by
  intro K L _ _ _ _ _ _ c
  let _ := (constantCoeff : PowerSeries K →+* K).toAlgebra
  intro s
  have hs := branch_residue_unique c s
  refine ⟨hs, ?_⟩
  intro B M _ _ _ W _ ρ τ H r h red ev q
  have he (m : Multiplicative M) :
      ((ev (red q)).val m : K) = s (branchUnits ρ τ r q m) :=
    reduce_tensor (s.comp r) (q.val m)
  constructor
  · apply MonoidHom.ext
    intro m
    apply Units.ext
    exact (he m).trans (hs _)
  · intro m a ha
    apply Units.ext
    rw [he]
    have hu : (branchUnits ρ τ r q m : integralClosure (PowerSeries K) L) =
        algebraMap (PowerSeries K) (integralClosure (PowerSeries K) L) (C (a : K)) :=
      Subtype.ext (congrArg Units.val ha)
    rw [hu, s.commutes]
    exact constantCoeff_C _

end Langlands.Ngo.Local
