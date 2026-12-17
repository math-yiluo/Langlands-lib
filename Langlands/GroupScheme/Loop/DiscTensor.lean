import Langlands.GroupScheme.Loop
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.AdicCompletion.Completeness

/-! # Tensor description of truncated discs -/

noncomputable section

universe u

open PowerSeries TensorProduct
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.GroupScheme.Loop.DiscTensor

variable (A : Type u) [CommRing A] (n : ℕ)

abbrev ideal := Ideal.span {(X : PowerSeries A) ^ n}
abbrev RingAt := PowerSeries A ⧸ ideal A n
abbrev proj := Ideal.Quotient.mk (ideal A n)

private def coefficients : RingAt A n →ₗ[A] (Fin n → A) :=
  ((ideal A n).restrictScalars A).liftQ (LinearMap.pi fun i : Fin n => coeff i.val) (by
    intro x hx
    change x ∈ Ideal.span {(X : PowerSeries A) ^ n} at hx
    rw [Ideal.mem_span_singleton, X_pow_dvd_iff] at hx
    exact funext fun i => hx i.val i.isLt)

private theorem coeff_proj (x : PowerSeries A) (i : Fin n) :
    coefficients A n (proj A n x) i = coeff i.val x := rfl

private theorem proj_eq_iff (x y : PowerSeries A) :
    proj A n x = proj A n y ↔ ∀ i : Fin n, coeff i.val x = coeff i.val y := by
  rw [proj, Ideal.Quotient.eq, ideal, Ideal.mem_span_singleton, X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]
  exact ⟨fun h i => h _ i.isLt, fun h i hi => h ⟨i, hi⟩⟩

private theorem injective_coefficients : Function.Injective (coefficients A n) := by
  intro x y h
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact (proj_eq_iff A n x y).mpr (fun i => congrFun h i)

instance finite : Module.Finite A (RingAt A n) := by
  let g : (Fin n → A) →ₗ[A] RingAt A n :=
    (Ideal.Quotient.mkₐ A (ideal A n)).toLinearMap.comp
      (LinearMap.lsum A (fun _ : Fin n => A) A fun i =>
        (LinearMap.id (R := A)).smulRight (X ^ i.val : PowerSeries A))
  apply Module.Finite.of_surjective g
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨fun i => coeff i.val x, ?_⟩
  apply (proj_eq_iff A n _ _).mpr
  intro i
  simp [LinearMap.lsum_apply, coeff_X_pow, smul_eq_mul, Fin.val_inj]

private theorem expansion (x : PowerSeries A) :
    proj A n x = ∑ i : Fin n, coeff i.val x • proj A n (X ^ i.val) := by
  apply injective_coefficients
  ext i
  simp [-map_pow, coeff_proj, coeff_X_pow, smul_eq_mul, Fin.val_inj]

variable (K : Type u) [Field K] [Algebra K A]

private def change : RingAt K n →ₐ[PowerSeries K] RingAt A n :=
  Ideal.quotientMapₐ (ideal A n) (Algebra.ofId _ _) (by
    rw [ideal, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    change PowerSeries.map (algebraMap K A) (X ^ n) ∈ ideal A n
    rw [map_pow, map_X]
    exact Ideal.subset_span (Set.mem_singleton _))

private theorem tower : IsScalarTower K (PowerSeries K) (RingAt A n) := by
  refine IsScalarTower.of_algebraMap_eq (R := K) (S := PowerSeries K) (A := RingAt A n) ?_
  intro k
  change proj A n (algebraMap K (PowerSeries A) k) =
    proj A n (PowerSeries.map (algebraMap K A) (algebraMap K (PowerSeries K) k))
  rw [PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply, map_C]
  rfl

private def fromTensor : RingAt K n ⊗[K] A →ₐ[PowerSeries K] RingAt A n :=
  letI := tower A n K
  Algebra.TensorProduct.lift (change A n K) (IsScalarTower.toAlgHom K A (RingAt A n))
    fun _ _ => Commute.all _ _

private theorem fromTensor_proj (x : PowerSeries K) (a : A) :
    fromTensor A n K (proj K n x ⊗ₜ[K] a) =
      proj A n (PowerSeries.map (algebraMap K A) x * C a) := by
  rw [map_mul]
  rfl

private def split (z : RingAt A n) : RingAt K n ⊗[K] A :=
  ∑ i : Fin n, proj K n (X ^ i.val) ⊗ₜ[K] coefficients A n z i

private theorem split_fromTensor (z : RingAt K n ⊗[K] A) :
    split A n K (fromTensor A n K z) = z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add]
    conv_rhs => rw [← hx, ← hy]
    simp only [split, map_add, Pi.add_apply, tmul_add, Finset.sum_add_distrib]
  | tmul x a =>
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [fromTensor_proj, split]
    conv_rhs => rw [expansion K n x, sum_tmul]
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_proj, coeff_mul_C, coeff_map, smul_tmul, Algebra.smul_def]

private theorem fromTensor_split (z : RingAt A n) :
    fromTensor A n K (split A n K z) = z := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [split, map_sum]
  conv_rhs => rw [expansion A n x]
  apply Finset.sum_congr rfl
  intro i _
  rw [fromTensor_proj, coeff_proj, map_pow, map_X, map_mul, mul_comm]
  exact (Algebra.smul_def (coeff i.val x) (proj A n (X ^ i.val))).symm

/-- The tensor model of a truncated disc, as an algebra over the full base disc. -/
def equiv : RingAt K n ⊗[K] A ≃ₐ[PowerSeries K] RingAt A n :=
  AlgEquiv.ofBijective (fromTensor A n K)
    ⟨Function.LeftInverse.injective (split_fromTensor A n K),
      Function.RightInverse.surjective (fromTensor_split A n K)⟩

/-- Truncate a series directly into the tensor model. -/
def truncate : PowerSeries A →ₐ[PowerSeries K] RingAt K n ⊗[K] A :=
  (equiv A n K).symm.toAlgHom.comp (Ideal.Quotient.mkₐ (PowerSeries K) (ideal A n))

theorem truncate_eq (x : PowerSeries A) :
    truncate A n K x = ∑ i : Fin n, proj K n (X ^ i.val) ⊗ₜ[K] coeff i.val x := by
  apply (equiv A n K).injective
  exact ((equiv A n K).apply_symm_apply (proj A n x)).trans (fromTensor_split A n K _).symm

theorem truncate_surjective : Function.Surjective (truncate A n K) :=
  (equiv A n K).symm.surjective.comp Ideal.Quotient.mk_surjective

theorem truncate_ker : RingHom.ker (truncate A n K) = ideal A n := by
  ext x
  rw [RingHom.mem_ker]
  change (equiv A n K).symm (proj A n x) = 0 ↔ _
  rw [map_eq_zero_iff _ (equiv A n K).symm.injective, Ideal.Quotient.eq_zero_iff_mem]

theorem truncate_natural {A' : Type u} [CommRing A'] [Algebra K A'] (a : A →ₐ[K] A')
    (x : PowerSeries A) :
    Algebra.TensorProduct.lTensor (S := RingAt K n) (RingAt K n) a (truncate A n K x) =
    truncate A' n K (PowerSeries.map a.toRingHom x) := by
  rw [truncate_eq, truncate_eq, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_map]
  rfl

/-- A positive power gives a cofinal sequence in the adic filtration. -/
theorem complete (hn : 0 < n) : IsAdicComplete (ideal A n) (PowerSeries A) := by
  let I := Ideal.span {(X : PowerSeries A)}
  have h : ideal A n = I ^ n := (Ideal.span_singleton_pow _ _).symm
  rw [h]
  have hle (m : ℕ) : (I ^ n) ^ m ≤ I ^ m := by
    rw [← pow_mul]
    exact Ideal.pow_le_pow_right (Nat.le_mul_of_pos_left _ hn)
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    exact IsHausdorff.haus' (I := I) x fun m =>
      (hx m).mono (Submodule.smul_mono_left (hle m))
  · intro f hf
    obtain ⟨x, hx⟩ := IsPrecomplete.prec' (I := I) f fun {m _} hmn =>
      (hf hmn).mono (Submodule.smul_mono_left (hle m))
    refine ⟨x, fun m => (hf (Nat.le_mul_of_pos_left m hn)).trans ?_⟩
    rw [← pow_mul]
    exact hx _

end Langlands.GroupScheme.Loop.DiscTensor
