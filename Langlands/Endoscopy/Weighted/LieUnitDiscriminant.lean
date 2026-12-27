import Langlands.Endoscopy.Weighted.HyperspecialUnit
import Langlands.Weil.Representation.Semisimplification
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-! # Reduction of the adjoint characteristic polynomial and the unit discriminant -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Polynomial
open scoped ValuativeRel

variable {F : Type*} [Field F] {L : Type*} [LieRing L] [LieAlgebra F L]
  [FiniteDimensional F L]

/-- The discriminant is the signed coefficient at the dimension of the Lie
centralizer. No regularity of `x` is needed. -/
theorem lieDiscriminant_eq_signed_coeff (x : L) :
    lieDiscriminant F x = (-1) ^ Module.finrank F (L ⧸ LinearMap.ker (LieAlgebra.ad F L x)) *
      (LieAlgebra.ad F L x).charpoly.coeff (Module.finrank F (LinearMap.ker (LieAlgebra.ad F L x))) := by
  let A := LieAlgebra.ad F L x
  let W := LinearMap.ker A
  have hW : W ≤ W.comap A := by
    intro y hy
    change A y ∈ W
    rw [LinearMap.mem_ker.mp hy]
    exact W.zero_mem
  have hz : (A.restrict hW : W →ₗ[F] W) = 0 :=
    LinearMap.ext fun v => Subtype.ext (LinearMap.mem_ker.mp v.property)
  change (W.mapQ W A hW).det = _ * A.charpoly.coeff (Module.finrank F W)
  rw [LinearMap.det_eq_sign_charpoly_coeff,
    FiniteRepresentation.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W A hW, hz,
    LinearMap.charpoly_zero, Polynomial.coeff_X_pow_mul', ite_eq_left, Nat.sub_self]
  exact le_rfl

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Reduction of an integral scalar is nonzero exactly at normalized absolute value one. -/
theorem normalizedAbs_integer_eq_one_iff (a : 𝒪[F]) :
    LocalField.residueNormalizedAbsoluteValue F a = 1 ↔ IsLocalRing.residue 𝒪[F] a ≠ 0 := by
  rw [Ne, IsLocalRing.residue_eq_zero_iff, FML.mem_maximalIdeal_iff_ord_pos, not_lt]
  have hn := (FML.ord_nonneg_iff_mem_integer F (a : F)).2 a.property
  constructor
  · intro h
    have h0 : (a : F) ≠ 0 := by
      intro ha
      rw [ha, map_zero] at h
      exact zero_ne_one h
    rw [LocalField.residueNormalizedAbsoluteValue_of_ne_zero F h0] at h
    have hq : 1 < (LocalField.residueCardinality F : ℝ) := by
      exact_mod_cast LocalField.residueCardinality_gt_one F
    have he := zpow_right_injective₀ (zero_lt_one.trans hq) hq.ne'
      (h.trans (zpow_zero _).symm)
    rw [FML.ord_of_ne_zero F h0, he, neg_zero, WithTop.coe_zero]
  · intro ha
    have ho : FML.ord F (a : F) = ((0 : ℤ) : WithTop ℤ) := by
      rw [WithTop.coe_zero]
      exact le_antisymm ha hn
    rw [LocalField.residueNormalizedAbsoluteValue_of_ord_eq F ho, neg_zero, zpow_zero]

/-- Test the unit condition using any integral lift of the adjoint characteristic
polynomial, at the generic Lie centralizer dimension. -/
theorem lieDiscriminantFactor_eq_one_iff_residue_coeff (x : L) (p : Polynomial ↥𝒪[F])
    (hp : p.map (algebraMap ↥𝒪[F] F) = (LieAlgebra.ad F L x).charpoly) :
    lieDiscriminantFactor F x = 1 ↔
      (p.map (IsLocalRing.residue 𝒪[F])).coeff
        (Module.finrank F (LinearMap.ker (LieAlgebra.ad F L x))) ≠ 0 := by
  rw [lieDiscriminantFactor, lieDiscriminant_eq_signed_coeff, ← hp, coeff_map, coeff_map,
    map_mul, map_pow, AbsoluteValue.map_neg, map_one, one_pow, one_mul, Real.sqrt_eq_one]
  exact normalizedAbs_integer_eq_one_iff _

open scoped TensorProduct

/-- An integral model of the adjoint endomorphism gives the test directly
on its scalar extension to the residue field. -/
theorem lieDiscriminantFactor_eq_one_iff_baseChange_coeff (x : L)
    {V : Type*} [AddCommGroup V] [Module ↥𝒪[F] V] [Module.Free ↥𝒪[F] V]
    [Module.Finite ↥𝒪[F] V] (A : Module.End ↥𝒪[F] V)
    (e : F ⊗[↥𝒪[F]] V ≃ₗ[F] L)
    (h : e.conj (A.baseChange F) = LieAlgebra.ad F L x) :
    lieDiscriminantFactor F x = 1 ↔
      (A.baseChange (IsLocalRing.ResidueField ↥𝒪[F])).charpoly.coeff
        (Module.finrank F (LinearMap.ker (LieAlgebra.ad F L x))) ≠ 0 := by
  rw [LinearMap.charpoly_baseChange]
  apply lieDiscriminantFactor_eq_one_iff_residue_coeff x A.charpoly
  rw [← h, LinearEquiv.charpoly_conj, LinearMap.charpoly_baseChange]

variable {L₀ : Type*} [LieRing L₀] [LieAlgebra (IsLocalRing.ResidueField ↥𝒪[F]) L₀]
  [FiniteDimensional (IsLocalRing.ResidueField ↥𝒪[F]) L₀]

/-- The two adjoint characteristic polynomials arise from a common integral
polynomial. This condition does not require the centralizer dimension to be
preserved. -/
def AdjointCharpolyReduction (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    {L₀ : Type*} [LieRing L₀] [LieAlgebra (IsLocalRing.ResidueField ↥𝒪[F]) L₀]
    [FiniteDimensional (IsLocalRing.ResidueField ↥𝒪[F]) L₀] (x : L) (y : L₀) : Prop :=
  ∃ p : Polynomial ↥𝒪[F],
    p.map (algebraMap ↥𝒪[F] F) = (LieAlgebra.ad F L x).charpoly ∧
    p.map (IsLocalRing.residue 𝒪[F]) =
      (LieAlgebra.ad (IsLocalRing.ResidueField ↥𝒪[F]) L₀ y).charpoly

/-- A single integral endomorphism realizing both adjoints suffices. -/
theorem AdjointCharpolyReduction.of_conj {x : L} {y : L₀}
    {V : Type*} [AddCommGroup V] [Module ↥𝒪[F] V] [Module.Free ↥𝒪[F] V]
    [Module.Finite ↥𝒪[F] V] (A : Module.End ↥𝒪[F] V)
    (e : F ⊗[↥𝒪[F]] V ≃ₗ[F] L)
    (e₀ : (IsLocalRing.ResidueField ↥𝒪[F]) ⊗[↥𝒪[F]] V ≃ₗ[IsLocalRing.ResidueField ↥𝒪[F]] L₀)
    (h : e.conj (A.baseChange F) = LieAlgebra.ad F L x)
    (h₀ : e₀.conj (A.baseChange (IsLocalRing.ResidueField ↥𝒪[F])) =
      LieAlgebra.ad (IsLocalRing.ResidueField ↥𝒪[F]) L₀ y) :
    AdjointCharpolyReduction F x y := by
  refine ⟨A.charpoly, ?_, ?_⟩
  · rw [← h, LinearEquiv.charpoly_conj, LinearMap.charpoly_baseChange]
  · rw [← h₀, LinearEquiv.charpoly_conj, LinearMap.charpoly_baseChange]
    rfl

/-- The special adjoint is tested at the dimension of the generic kernel. -/
theorem AdjointCharpolyReduction.factor_eq_one_iff {x : L} {y : L₀}
    (h : AdjointCharpolyReduction F x y) :
    lieDiscriminantFactor F x = 1 ↔
      (LieAlgebra.ad (IsLocalRing.ResidueField ↥𝒪[F]) L₀ y).charpoly.coeff
        (Module.finrank F (LinearMap.ker (LieAlgebra.ad F L x))) ≠ 0 := by
  obtain ⟨p, hp, hp₀⟩ := h
  rw [← hp₀]
  exact lieDiscriminantFactor_eq_one_iff_residue_coeff x p hp

end Langlands.Endoscopy.Weighted
