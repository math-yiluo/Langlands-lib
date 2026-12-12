import Langlands.Group.GL.IntegralReduction

/-!
# Conjugacy lifting for integral matrices of invertible order

The averaging matrix intertwines two finite-order matrices with the same reduction.
Its reduction is the order exponent times the identity, so it is invertible when
that exponent is a unit. This gives the conjugacy lifting step in Kazhdan's lemma
on integral conjugates and the finite-order centralizer.
-/

namespace Langlands.KazhdanPatterson

open Matrix IsLocalRing

/-- The sum of the translates of the identity under left multiplication by `t`
and right multiplication by `s⁻¹`. -/
def torsionAveragingMatrix {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (s t : GeneralLinearGroup ι R) (m : ℕ) : Matrix ι ι R :=
  ∑ i ∈ Finset.range m, (t ^ i).val * ((s ^ i)⁻¹).val

/-- Two matrices killed by the same unit exponent are conjugate if their reductions agree. -/
theorem exists_intertwiner_of_reduction_eq {R ι : Type*} [CommRing R] [IsLocalRing R]
    [Fintype ι] [DecidableEq ι] (s t : GeneralLinearGroup ι R) {m : ℕ}
    (hs : s ^ m = 1) (ht : t ^ m = 1) (hm : IsUnit (m : R))
    (hred : GeneralLinearGroup.map (residue R) s = GeneralLinearGroup.map (residue R) t) :
    ∃ y : GeneralLinearGroup ι R, t * y = y * s := by
  let f (i : ℕ) := (t ^ i).val * ((s ^ i)⁻¹).val
  let X := torsionAveragingMatrix s t m
  have hmap (i : ℕ) : (residue R).mapMatrix (f i) = 1 := by
    change (residue R).mapMatrix ((t ^ i).val * ((s ^ i)⁻¹).val) = 1
    rw [map_mul]
    change (GeneralLinearGroup.map (residue R) (t ^ i)).val *
      (GeneralLinearGroup.map (residue R) ((s ^ i)⁻¹)).val = 1
    rw [map_inv, map_pow, map_pow, hred]
    exact Units.mul_inv _
  have hXmap : (residue R).mapMatrix X =
      algebraMap (ResidueField R) (Matrix ι ι (ResidueField R)) (m : ResidueField R) := by
    change (residue R).mapMatrix (∑ i ∈ Finset.range m, f i) = _
    rw [map_sum]
    simp only [hmap, Finset.sum_const, Finset.card_range, nsmul_one, map_natCast]
  have hXunit : IsUnit X.det := by
    apply isUnit_of_map_unit (residue R)
    rw [RingHom.map_det, hXmap]
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    exact (by simpa only [map_natCast] using hm.map (residue R) :
      IsUnit (m : ResidueField R)).map (algebraMap _ _)
  have hnext (i : ℕ) : t.val * f i * (s⁻¹).val = f (i + 1) := by
    change t.val * ((t ^ i).val * ((s ^ i)⁻¹).val) * (s⁻¹).val =
      (t ^ (i + 1)).val * ((s ^ (i + 1))⁻¹).val
    rw [pow_succ' t, pow_succ' s, _root_.mul_inv_rev]
    simp only [Units.val_mul, mul_assoc]
  have hend : f m = f 0 := by
    change (t ^ m).val * ((s ^ m)⁻¹).val = (t ^ 0).val * ((s ^ 0)⁻¹).val
    rw [ht, hs]
    simp
  have hshift : t.val * X * (s⁻¹).val = X := by
    change t.val * (∑ i ∈ Finset.range m, f i) * (s⁻¹).val = ∑ i ∈ Finset.range m, f i
    simp only [Finset.mul_sum, Finset.sum_mul, hnext]
    apply add_right_cancel (b := f 0)
    rw [← Finset.sum_range_succ', ← hend, Finset.sum_range_succ]
  obtain ⟨y, hy⟩ := (Matrix.isUnit_iff_isUnit_det X).mpr hXunit
  refine ⟨y, Units.ext ?_⟩
  change t.val * y.val = y.val * s.val
  rw [hy]
  simpa only [mul_assoc, Units.inv_mul, mul_one] using congrArg (· * s.val) hshift

/-- Conjugacy of reductions lifts to integral conjugacy for matrices killed by a
common unit exponent. -/
theorem exists_integral_intertwiner_of_reduction_intertwiner {F : Type*} [Field F]
    (O : Subring F) [IsLocalRing O] {r m : ℕ}
    (s t : GeneralLinearGroup (Fin (r + 1)) O) (hs : s ^ m = 1) (ht : t ^ m = 1)
    (hm : IsUnit (m : O)) (z : GeneralLinearGroup (Fin (r + 1)) (ResidueField O))
    (hz : GeneralLinearGroup.map (residue O) t * z = z * GeneralLinearGroup.map (residue O) s) :
    ∃ y : GeneralLinearGroup (Fin (r + 1)) O, t * y = y * s := by
  let x := GeneralLinear.IntegralReduction.liftUnit O r z
  have hx : GeneralLinearGroup.map (residue O) x = z := by
    simpa only [GeneralLinear.IntegralReduction.reduction, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, GeneralLinear.IntegralReduction.lift,
      MulEquiv.symm_apply_apply, x] using GeneralLinear.IntegralReduction.reduction_lift O r z
  let s' := MulAut.conj x s
  have hs' : s' ^ m = 1 := by
    change (MulAut.conj x s) ^ m = 1
    rw [← map_pow, hs, map_one]
  have hred : GeneralLinearGroup.map (residue O) s' = GeneralLinearGroup.map (residue O) t := by
    change GeneralLinearGroup.map (residue O) (x * s * x⁻¹) = _
    rw [map_mul, map_mul, map_inv, hx, ← hz, mul_assoc, mul_inv_cancel, mul_one]
  obtain ⟨y, hy⟩ := exists_intertwiner_of_reduction_eq s' t hs' ht hm hred
  refine ⟨y * x, ?_⟩
  calc
    t * (y * x) = y * s' * x := by rw [← mul_assoc, hy]
    _ = (y * x) * s := by
      change y * (x * s * x⁻¹) * x = (y * x) * s
      group

end Langlands.KazhdanPatterson
