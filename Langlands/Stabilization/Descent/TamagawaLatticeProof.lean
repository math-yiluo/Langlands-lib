import Langlands.Stabilization.Descent.TamagawaLattice

/-! # Restriction of characters, transposed matrices and lattice covolumes -/

namespace Langlands.Stabilization.Descent

open MeasureTheory Module

private theorem restriction_index {A M B : Type*} [AddCommGroup A] [AddCommGroup M]
    [AddCommGroup B] (f : A →+ M) (r : M →+ B) (hi : Function.Injective (r.comp f)) :
    Nat.card r.ker * (r.comp f).range.index = f.range.index * r.range.index := by
  have htriv : f.range ⊓ r.ker = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨y, rfl⟩, hy⟩
    have hy0 : y = 0 := hi (by rw [map_zero]; exact hy)
    exact show f y = 0 by rw [hy0, map_zero]
  have hk := f.range.relIndex_mul_card r.ker
  rw [htriv, Nat.card_unique, mul_one] at hk
  rw [AddMonoidHom.range_comp, AddSubgroup.index_map, ← hk,
    ← AddSubgroup.relIndex_sup_left r.ker f.range, ← mul_assoc,
    AddSubgroup.relIndex_mul_index le_sup_left]

private theorem dual_covolume {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) {ι : Type*} [Fintype ι] (a : Basis ι ℤ A) (b : Basis ι ℤ B)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {LG LH : Submodule ℤ E} [DiscreteTopology LG] [IsZLattice ℝ LG]
    [DiscreteTopology LH] [IsZLattice ℝ LH]
    (j : Dual ℤ A ≃ₗ[ℤ] LG) (k : Dual ℤ B ≃ₗ[ℤ] LH) (hi : Function.Injective φ)
    (hc : ∀ y, (j (φ.toIntLinearMap.dualMap y) : E) = (k y : E)) :
    ZLattice.covolume LH μ = φ.range.index * ZLattice.covolume LG μ := by
  classical
  let u := a.dualBasis.map j
  let v := b.dualBasis.map k
  let w := u.ofZLatticeBasis ℝ LG
  have hidx : φ.range.index = (b.det (φ ∘ a)).natAbs := by
    let e := LinearEquiv.ofInjective φ.toIntLinearMap hi
    exact AddSubgroup.index_eq_natAbs_det b φ.range (a.map e)
  have hmat : w.toMatrix (Subtype.val ∘ v) =
      (b.toMatrix (φ ∘ a)).transpose.map (Int.cast : ℤ → ℝ) := by
    ext i l
    rw [Basis.toMatrix_apply, Matrix.map_apply, Matrix.transpose_apply,
      Basis.toMatrix_apply, Function.comp_apply, Function.comp_apply]
    change w.repr (k (b.dualBasis l) : E) i = _
    rw [← hc, show w = u.ofZLatticeBasis ℝ LG from rfl, Basis.ofZLatticeBasis_repr_apply]
    change (a.dualBasis.repr (j.symm (j (φ.toIntLinearMap.dualMap (b.dualBasis l)))) i : ℝ) = _
    rw [LinearEquiv.symm_apply_apply, Basis.dualBasis_repr]
    exact congrArg (Int.cast : ℤ → ℝ) (b.dualBasis_apply l (φ (a i)))
  rw [ZLattice.covolume_eq_det_mul_measureReal LH μ v w,
    ZLattice.covolume_eq_measure_fundamentalDomain LG μ (ZLattice.isAddFundamentalDomain u μ),
    hidx, Nat.cast_natAbs, Int.cast_abs, Basis.det_apply, hmat, ← Int.cast_det,
    Matrix.det_transpose, Basis.det_apply]

/-- The lattice equality (7) of VII.7.14 for a common Haar measure. -/
theorem tamagawaLattice : TamagawaLatticeStatement := by
  intro A M B _ _ _ f r _ _ ι _ a b E _ _ _ _ _ μ _ LG LH _ _ _ _ j k hi hc x
  have hv := dual_covolume (r.comp f) a b μ j k hi hc
  refine ⟨hv, ?_⟩
  have hr : (r.range.index : ℝ) ≠ 0 := by exact_mod_cast r.range.index_ne_zero_of_finite
  have he : (Nat.card r.ker : ℝ) * (r.comp f).range.index =
      f.range.index * (r.range.index : ℝ) := by exact_mod_cast restriction_index f r hi
  rw [hv, ← mul_assoc]
  congr 1
  exact (div_mul_eq_mul_div _ _ _).trans ((div_eq_iff hr).mpr he)

end Langlands.Stabilization.Descent
