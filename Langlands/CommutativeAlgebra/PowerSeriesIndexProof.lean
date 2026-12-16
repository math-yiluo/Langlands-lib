import Langlands.CommutativeAlgebra.PowerSeriesIndexStatement
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

/-! # Computing the index of a lattice by Smith normal form -/

namespace Langlands.CommutativeAlgebra

open Module IsLocalRing PowerSeries

universe u v w z

variable {K : Type u} [Field K]

/-- Restricting scalars from the disc to its coefficient field preserves length. -/
theorem powerSeries_length_eq (K : Type u) [Field K] (M : Type v) [AddCommGroup M]
    [Module K M] [Module (PowerSeries K) M] [IsScalarTower K (PowerSeries K) M] :
    Module.length K M = Module.length (PowerSeries K) M := by
  have hs : Function.Surjective (algebraMap (ResidueField K)
      (ResidueField (PowerSeries K))) := by
    intro x
    refine ⟨residue K (residueFieldOfPowerSeries x), ?_⟩
    apply residueFieldOfPowerSeries.injective
    rw [ResidueField.algebraMap_residue]
    change constantCoeff (C (residueFieldOfPowerSeries x)) = _
    rw [constantCoeff_C]
  rw [length_restrictScalars K (PowerSeries K) M, Module.length_eq_of_surjective hs,
    Module.length_eq_one (ResidueField (PowerSeries K)) (ResidueField (PowerSeries K)), mul_one]

/-- A nonzero series generates the power of the maximal ideal given by its order. -/
theorem powerSeries_span_eq_pow {a : PowerSeries K} (ha : a ≠ 0) :
    Ideal.span {a} = maximalIdeal (PowerSeries K) ^ a.order.toNat := by
  rw [maximalIdeal_eq_span_X, Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton]
  exact Associated.symm ⟨Unit_of_divided_by_X_pow_order a, by
    rw [Unit_of_divided_by_X_pow_order_nonzero ha, X_pow_order_mul_divXPowOrder]⟩

private theorem cyclic_length {a : PowerSeries K} (ha : a ≠ 0) :
    Module.length (PowerSeries K) (PowerSeries K ⧸ Ideal.span {a}) = a.order := by
  rw [powerSeries_span_eq_pow ha, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal,
    ENat.natCast_toNat (mt order_eq_top.mp ha)]

section Smith

open Submodule

variable {M : Type v} {N : Type w} [AddCommGroup M] [AddCommGroup N]
  [Module (PowerSeries K) M] [Module (PowerSeries K) N]
  {ι : Type z} [Fintype ι] [DecidableEq ι]

private theorem det_associated (b : Basis ι (PowerSeries K) M) (c : Basis ι (PowerSeries K) N)
    (f : M →ₗ[PowerSeries K] N) (hf : Function.Injective f)
    (h : finrank (PowerSeries K) f.range = finrank (PowerSeries K) N) :
    Associated (LinearMap.toMatrix b c f).det (∏ i, smithNormalFormCoeffs c h i) := by
  let e := (c.equiv b (Equiv.refl _)).trans (LinearEquiv.ofInjective f hf)
  let a := smithNormalFormTopBasis c h
  let d := smithNormalFormBotBasis c h
  let e' := a.equiv d (Equiv.refl _)
  have h₁ : LinearMap.toMatrix c c (f.range.subtype.comp e.toLinearMap) =
      LinearMap.toMatrix b c f := by
    ext i j
    simp [LinearMap.toMatrix_apply, e]
  have h₂ : LinearMap.toMatrix a a (f.range.subtype.comp e'.toLinearMap) =
      Matrix.diagonal (smithNormalFormCoeffs c h) := by
    ext i j
    simp [LinearMap.toMatrix_apply, e', d, smithNormalFormBotBasis_def, a,
      Matrix.diagonal_apply, Finsupp.single_apply, eq_comm]
    split <;> simp_all only
  rw [← h₁, ← Matrix.det_diagonal, ← h₂, LinearMap.det_toMatrix, LinearMap.det_toMatrix]
  exact LinearMap.associated_det_comp_equiv _ _ _

end Smith

/-- The index formula on the disc. -/
theorem powerSeriesIndex : PowerSeriesIndexStatement.{u,v,w,z} := by
  intro K _ M N _ _ _ _ _ _ ι _ _ b c f hf
  have h : finrank (PowerSeries K) f.range = finrank (PowerSeries K) N := by
    rw [← (LinearEquiv.ofInjective f hf).finrank_eq, finrank_eq_card_basis b, finrank_eq_card_basis c]
  have hne := Submodule.smithNormalFormCoeffs_ne_zero c h
  obtain ⟨u, hu⟩ := det_associated b c f hf h
  have he : Module.length (PowerSeries K) (N ⧸ f.range) =
      (LinearMap.toMatrix b c f).det.order := by
    rw [← add_zero (order _), ← order_zero_of_isUnit u.isUnit, ← order_mul, hu,
      (f.range.quotientEquivPiSpan c h).length_eq, Module.length_pi_of_fintype, order_prod]
    exact Finset.sum_congr rfl fun i _ ↦ cyclic_length (hne i)
  have hfin : Module.length K (N ⧸ f.range) ≠ ⊤ := by
    rw [powerSeries_length_eq, he, ← add_zero (order _), ← order_zero_of_isUnit u.isUnit,
      ← order_mul, hu, Ne, order_eq_top]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hne i
  have hn := (isFiniteLength_iff_isNoetherian_isArtinian.mp
    (Module.length_ne_top_iff.mp hfin)).1
  have hw := Module.length_eq_finrank K (N ⧸ f.range)
  rw [powerSeries_length_eq] at hw
  exact ⟨inferInstance, hw, he.symm.trans hw⟩

end Langlands.CommutativeAlgebra
