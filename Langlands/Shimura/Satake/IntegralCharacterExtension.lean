import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Ideal.GoingUp

/-! # Extension of a character along an integral inclusion -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.SatakeAlgebra

variable {Ω : Type*} [Field Ω]

/-- Over an algebraically closed field, a character of a subalgebra extends to every
commutative algebra integral over it. -/
theorem exists_algHom_extend [IsAlgClosed Ω] {A : Type*} [CommRing A] [Algebra Ω A]
    (R : Subalgebra Ω A) [Algebra.IsIntegral R A] (ω : R →ₐ[Ω] Ω) :
    ∃ χ : A →ₐ[Ω] Ω, ∀ r : R, χ r = ω r := by
  classical
  let m : Ideal R := RingHom.ker ω.toRingHom
  have hsurj : Function.Surjective ω := fun z => ⟨algebraMap Ω R z, by simp⟩
  have hm : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _ hsurj
  have hker : RingHom.ker (algebraMap R A) ≤ m := by
    intro r hr
    have : (r : A) = 0 := hr
    have hr0 : r = 0 := Subtype.ext this
    rw [hr0]
    exact zero_mem m
  obtain ⟨M, hM, hMm⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral m hker
  let _ : Field (A ⧸ M) := Ideal.Quotient.field M
  let π : A →ₐ[Ω] A ⧸ M := Ideal.Quotient.mkₐ Ω M
  let f : Ω →+* A ⧸ M := algebraMap Ω (A ⧸ M)
  -- elements of `R` reduce to their values under `ω`
  have hred (r : R) : π (r : A) = f (ω r) := by
    have hmem : r - algebraMap Ω R (ω r) ∈ m := by
      change ω (r - algebraMap Ω R (ω r)) = 0
      simp
    have hmemM : ((r - algebraMap Ω R (ω r) : R) : A) ∈ M := by
      have : r - algebraMap Ω R (ω r) ∈ M.comap (algebraMap R A) := by
        rw [← Ideal.under_def, hMm]
        exact hmem
      exact this
    have h0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hmemM
    change π _ = 0 at h0
    simp only [Subalgebra.coe_sub, Subalgebra.coe_algebraMap, map_sub, AlgHom.commutes] at h0
    rw [sub_eq_zero] at h0
    exact h0
  have hint : f.IsIntegral := by
    intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨p, hp, hpa⟩ := Algebra.IsIntegral.isIntegral (R := R) a
    refine ⟨p.map ω.toRingHom, hp.map _, ?_⟩
    have h1 := Polynomial.hom_eval₂ p (algebraMap R A) π.toRingHom a
    rw [hpa, map_zero] at h1
    have hcomp : f.comp ω.toRingHom = π.toRingHom.comp (algebraMap R A) := by
      ext r
      exact (hred r).symm
    rw [Polynomial.eval₂_map, hcomp]
    exact h1.symm
  have hbij := IsAlgClosed.ringHom_bijective_of_isIntegral f hint
  let e : Ω ≃+* A ⧸ M := RingEquiv.ofBijective f hbij
  refine ⟨{ toRingHom := e.symm.toRingHom.comp π.toRingHom, commutes' := fun z => ?_ }, ?_⟩
  · change e.symm (π (algebraMap Ω A z)) = z
    rw [AlgHom.commutes]
    exact e.symm_apply_apply z
  · intro r
    change e.symm (π (r : A)) = ω r
    rw [hred r]
    exact e.symm_apply_apply _

end Langlands.Shimura.SatakeAlgebra
