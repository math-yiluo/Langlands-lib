import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! # The simple arc locus in a smooth affine chart -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

universe u
open PowerSeries
namespace Langlands.Ngo.Nonstandard.SimpleArc
variable {A R Ω : Type u} [CommRing A] [CommRing R] [Field Ω]

private theorem complete_square (I : Ideal R) [IsAdicComplete I R] : IsAdicComplete (I ^ 2) R := by
  rw [isAdicComplete_iff]
  refine ⟨⟨fun x hx => IsHausdorff.haus' (I := I) x fun n => ?_⟩, ⟨fun f hf => ?_⟩⟩
  · refine SModEq.mono (Submodule.smul_mono_left ?_) (hx n)
    rw [← pow_mul]
    exact Ideal.pow_le_pow_right (by omega)
  · obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) f (by
      intro m n h
      refine SModEq.mono (Submodule.smul_mono_left ?_) (hf h)
      rw [← pow_mul]
      exact Ideal.pow_le_pow_right (by omega))
    refine ⟨L, fun n => (hf (show n ≤ 2 * n by omega)).trans ?_⟩
    rw [← pow_mul]
    exact hL _

private theorem mod_two (p q : PowerSeries R) :
    Ideal.Quotient.mk ((Ideal.span {(X : PowerSeries R)}) ^ 2) p =
      Ideal.Quotient.mk ((Ideal.span {(X : PowerSeries R)}) ^ 2) q ↔
    constantCoeff p = constantCoeff q ∧ coeff 1 p = coeff 1 q := by
  rw [Ideal.Quotient.eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]
  constructor
  · intro h
    exact ⟨by simpa [coeff_zero_eq_constantCoeff] using h 0 (by decide), h 1 (by decide)⟩
  · rintro ⟨h, h'⟩ m hm
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · simpa only [coeff_zero_eq_constantCoeff] using h
    · exact h'

section Lift
variable [Algebra A R] [Algebra.FormallySmooth A R]

/-- A relative derivation extends to an arc based at the identity. -/
theorem integrate (d : Derivation A R R) :
    ∃ g : R →ₐ[A] PowerSeries R, ∀ r, constantCoeff (g r) = r ∧ coeff 1 (g r) = d r := by
  let I : Ideal (PowerSeries R) := Ideal.span {X}
  have : IsAdicComplete (I ^ 2) (PowerSeries R) := complete_square I
  let p (r : R) : PowerSeries R := C r + C (d r) * X
  have pc (r : R) : constantCoeff (p r) = r := by simp [p]
  have pl (r : R) : coeff 1 (p r) = d r := by simp [p, coeff_C]
  let q := Ideal.Quotient.mk (I ^ 2)
  let f : R →ₐ[A] (PowerSeries R ⧸ I ^ 2) :=
    { toFun := fun r => q (p r)
      map_one' := by simp [p]
      map_zero' := by simp [p]
      map_mul' := fun r s => by
        rw [← map_mul, mod_two, pc, map_mul, pc, pc, pl, coeff_one_mul, pc, pc, pl, pl]
        simp only [Derivation.leibniz, smul_eq_mul, true_and]
        ac_rfl
      map_add' := fun r s => by rw [← map_add, mod_two]; simp [pc, pl]
      commutes' := fun a => by
        change q (p _) = q (algebraMap A (PowerSeries R) a)
        rw [PowerSeries.algebraMap_apply]
        simp [p] }
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  refine ⟨g, fun r => ?_⟩
  have h := (mod_two (g r) (p r)).mp (DFunLike.congr_fun hg r)
  rwa [pc, pl] at h

/-- Detect a nonzero value of a field-valued derivation by a derivation on the chart. -/
theorem detect [Algebra R Ω] [Algebra A Ω] [IsScalarTower A R Ω] (d : Derivation A R Ω) (a : R) (ha : d a ≠ 0) :
    ∃ d' : Derivation A R R, algebraMap R Ω (d' a) ≠ 0 := by
  obtain ⟨s, hs⟩ := Module.projective_def.mp
    (inferInstance : Module.Projective R (KaehlerDifferential A R))
  let z := KaehlerDifferential.D A R a
  by_contra! h
  apply ha
  rw [← Derivation.liftKaehlerDifferential_comp_D]
  change d.liftKaehlerDifferential z = 0
  rw [← hs z, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have he : algebraMap R Ω (s z i) = 0 :=
    h (((Finsupp.lapply i).comp s).compDer (KaehlerDifferential.D A R))
  rw [map_smul, Algebra.smul_def, he, zero_mul]

end Lift

theorem order_lt_two (p : PowerSeries Ω) :
    p.order < 2 ↔ constantCoeff p ≠ 0 ∨ coeff 1 p ≠ 0 := by
  change p.order < ((2 : ℕ) : ℕ∞) ↔ _
  rw [← not_le, nat_le_order_iff]
  constructor
  · contrapose!
    rintro ⟨h, h'⟩ i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simpa only [coeff_zero_eq_constantCoeff] using h
    · exact h'
  · rintro (h | h) hzero
    · exact h (by simpa only [coeff_zero_eq_constantCoeff] using hzero 0 (by decide))
    · exact h (hzero 1 (by decide))

/-- Either the equation or some relative derivative is nonzero. -/
def locus (f : A →+* R) (a : R) : TopologicalSpace.Opens (PrimeSpectrum R) :=
  let := f.toAlgebra
  PrimeSpectrum.basicOpen a ⊔ ⨆ d : Derivation A R R, PrimeSpectrum.basicOpen (d a)

/-- A point of a smooth affine chart is in the simple locus exactly when
there is a relative formal arc witnessing order less than two. -/
theorem mem_locus (f : A →+* R) (hf : f.Smooth) (a : R) (x : R →+* Ω) :
    (⟨RingHom.ker x, RingHom.ker_isPrime x⟩ : PrimeSpectrum R) ∈ locus f a ↔
      ∃ g : R →+* PowerSeries Ω, constantCoeff.comp g = x ∧
        g.comp f = C.comp (x.comp f) ∧ (g a).order < 2 := by
  let := f.toAlgebra
  let := x.toAlgebra
  let := (x.comp f).toAlgebra
  have : IsScalarTower A R Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Smooth A R := hf.toAlgebra
  change _ ∈ (PrimeSpectrum.basicOpen a ⊔ ⨆ d : Derivation A R R, PrimeSpectrum.basicOpen (d a)) ↔ _
  rw [TopologicalSpace.Opens.mem_sup, TopologicalSpace.Opens.mem_iSup]
  simp only [PrimeSpectrum.mem_basicOpen, RingHom.mem_ker]
  constructor
  · rintro (ha | ⟨d, hd⟩)
    · refine ⟨C.comp x, RingHom.ext (fun r => constantCoeff_C _), rfl, (order_lt_two _).mpr (.inl ?_)⟩
      simpa only [RingHom.comp_apply, constantCoeff_C] using ha
    obtain ⟨g, hg⟩ := integrate d
    refine ⟨(PowerSeries.map x).comp g.toRingHom, RingHom.ext (fun r => ?_),
      RingHom.ext (fun r => ?_), (order_lt_two _).mpr (.inr ?_)⟩
    · change constantCoeff (PowerSeries.map x (g r)) = x r
      rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, (hg _).1]
    · change PowerSeries.map x (g (algebraMap A R r)) = C (x (algebraMap A R r))
      rw [g.commutes, PowerSeries.algebraMap_apply, map_C]
    · change coeff 1 (PowerSeries.map x (g a)) ≠ 0
      rwa [coeff_map, (hg _).2]
  · rintro ⟨g, hx, hf', ha⟩
    have hc (r : R) : constantCoeff (g r) = x r := DFunLike.congr_fun hx r
    rcases (order_lt_two _).mp ha with ha | ha
    · exact .inl (by rwa [hc] at ha)
    right
    let l : R →ₗ[A] Ω :=
      { toFun := fun r => coeff 1 (g r)
        map_add' := fun r s => by rw [map_add, map_add]
        map_smul' := fun r s => by
          change coeff 1 (g (r • s)) = r • coeff 1 (g s)
          rw [Algebra.smul_def, map_mul, Algebra.smul_def]
          have hr : g (algebraMap A R r) = C (algebraMap A Ω r) := DFunLike.congr_fun hf' r
          rw [hr, coeff_C_mul] }
    let d : Derivation A R Ω := Derivation.mk' l (fun r s => by
      change coeff 1 (g (r * s)) = r • coeff 1 (g s) + s • coeff 1 (g r)
      rw [map_mul, coeff_one_mul, hc, hc, Algebra.smul_def, Algebra.smul_def]
      change _ = x r * _ + x s * _
      ac_rfl)
    exact detect d a ha

end Langlands.Ngo.Nonstandard.SimpleArc
