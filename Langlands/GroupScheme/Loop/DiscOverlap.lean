import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Testing integrality on the ordinary overlap of discs -/

open PowerSeries Algebra.TensorProduct
open scoped TensorProduct

namespace Langlands.GroupScheme.Loop

variable {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]

private theorem comp_constants_mod (a : PowerSeries B →+* T) (t : T) (ht : a X = t) :
    let π := Ideal.Quotient.mk (Ideal.span {t})
    π.comp (constantCoeff.comp (PowerSeries.map (a.comp C))) = π.comp a := by
  intro π
  apply RingHom.ext
  intro x
  have e : constantCoeff (PowerSeries.map (a.comp C) x) = a (C (constantCoeff x)) := by
    simp only [← coeff_zero_eq_constantCoeff, coeff_map, RingHom.comp_apply]
  simp only [RingHom.comp_apply, e]
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, ← map_sub, ← ht]
  apply map_dvd
  simp [X_dvd_iff]

private theorem reflects_powers (w : T →+* PowerSeries T) (t : T) (hw : w t = X)
    (h : (Ideal.Quotient.mk (Ideal.span {t})).comp (constantCoeff.comp w) =
      Ideal.Quotient.mk (Ideal.span {t})) (n : ℕ) (x : T) (hx : X ^ n ∣ w x) : t ^ n ∣ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨z, hz⟩ := hx
    rw [pow_succ', mul_assoc] at hz
    have hd : t ∣ x := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem,
        ← RingHom.congr_fun h x]
      simp [hz]
    obtain ⟨y, rfl⟩ := hd
    rw [map_mul, hw] at hz
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih y ⟨z, X_mul_injective hz⟩)

/-- Map the ordinary tensor square into power series over itself by lifting the two
coefficient maps. Divisibility by every power of the parameter is reflected. -/
theorem exists_discOverlap_map (f : A →+* B)
    [Algebra (PowerSeries A) (PowerSeries B)]
    (hf : algebraMap (PowerSeries A) (PowerSeries B) = PowerSeries.map f) :
    let D := PowerSeries B ⊗[PowerSeries A] PowerSeries B
    let a : PowerSeries B →+* D := includeLeftRingHom
    let b : PowerSeries B →+* D := includeRight.toRingHom
    ∃ w : D →+* PowerSeries D, w.comp a = PowerSeries.map (a.comp C) ∧
      w.comp b = PowerSeries.map (b.comp C) ∧ w (a X) = X ∧
      ∀ (n : ℕ) (x : D), X ^ n ∣ w x → a X ^ n ∣ x := by
  intro D a b
  have agree (z : PowerSeries A) : a (PowerSeries.map f z) = b (PowerSeries.map f z) := by
    rw [← hf]
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul z
  have hX : b X = a X := by simpa using (agree X).symm
  let u := PowerSeries.map (a.comp C)
  let v := PowerSeries.map (b.comp C)
  have hu (z : PowerSeries A) : v (algebraMap (PowerSeries A) (PowerSeries B) z) =
      u (algebraMap (PowerSeries A) (PowerSeries B) z) := by
    ext n
    simp only [u, v, hf, coeff_map, RingHom.comp_apply]
    simpa using (agree (C (coeff n z))).symm
  let : Algebra (PowerSeries A) (PowerSeries D) :=
    (u.comp (algebraMap (PowerSeries A) (PowerSeries B))).toAlgebra
  let : Module (PowerSeries A) (PowerSeries D) := Algebra.toModule
  let l : PowerSeries B →ₐ[PowerSeries A] PowerSeries D := { u with commutes' := fun _ => rfl }
  let r : PowerSeries B →ₐ[PowerSeries A] PowerSeries D := { v with commutes' := hu }
  let w := (Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _)).toRingHom
  have hl : w.comp a = u := by
    apply RingHom.ext
    intro x
    change Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _)
      (x ⊗ₜ[PowerSeries A] 1) = l x
    rw [lift_tmul, map_one, mul_one]
  have hr : w.comp b = v := by
    apply RingHom.ext
    intro x
    change Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _)
      ((1 : PowerSeries B) ⊗ₜ[PowerSeries A] x) = r x
    rw [lift_tmul, map_one, one_mul]
  have hw : w (a X) = X := (RingHom.congr_fun hl X).trans (map_X _)
  refine ⟨w, hl, hr, hw, reflects_powers w _ hw ?_⟩
  apply Algebra.TensorProduct.ringHom_ext
  · rw [RingHom.comp_assoc, RingHom.comp_assoc, show w.comp includeLeftRingHom = u from hl]
    exact comp_constants_mod a _ rfl
  · rw [RingHom.comp_assoc, RingHom.comp_assoc, show w.comp includeRight.toRingHom = v from hr]
    exact comp_constants_mod b _ hX

/-- Test whether a fraction comes from `T` by testing its image in Laurent series. -/
theorem exists_of_discOverlap_integral {L : Type*} [CommRing L] [Algebra T L]
    (t : T) [IsLocalization.Away t L] (w : T →+* PowerSeries T) (hw : w t = X)
    (href : ∀ (n : ℕ) (x : T), X ^ n ∣ w x → t ^ n ∣ x)
    (v : L →+* LaurentSeries T)
    (hv : ∀ y : T, v (algebraMap T L y) = HahnSeries.ofPowerSeries ℤ T (w y))
    (x : L) (hx : ∃ s : PowerSeries T, HahnSeries.ofPowerSeries ℤ T s = v x) :
    ∃ y : T, algebraMap T L y = x := by
  obtain ⟨s, hs⟩ := hx
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj t x
  have hd : X ^ n ∣ w a := by
    refine ⟨s, HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_⟩
    rw [← hv, ← ha, map_mul, map_pow, hv, hw, ← hs, map_mul, map_pow, mul_comm]
  obtain ⟨y, rfl⟩ := href n a hd
  refine ⟨y, ?_⟩
  apply ((IsLocalization.Away.algebraMap_isUnit (S := L) t).pow n).mul_left_inj.mp
  rw [ha, map_mul, map_pow, mul_comm]

end Langlands.GroupScheme.Loop
