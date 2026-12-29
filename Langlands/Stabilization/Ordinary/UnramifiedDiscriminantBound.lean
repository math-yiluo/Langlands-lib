import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.RingTheory.Unramified.Locus

/-! # A relative different bound for Galois extensions of number fields -/

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped nonZeroDivisors Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u

namespace Langlands.Stabilization.Ordinary

variable {F L : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

open FractionalIdeal in
/-- An ideal of the base whose extension divides the different divides the relative degree. -/
private theorem degree_mem_of_different_le_map {I : Ideal (𝓞 F)} (hI : I ≠ ⊥)
    (h : differentIdeal (𝓞 F) (𝓞 L) ≤ I.map (algebraMap (𝓞 F) (𝓞 L))) :
    (Module.finrank F L : 𝓞 F) ∈ I := by
  rw [differentialIdeal_le_iff (K := F) (L := L) (Ideal.map_ne_bot_of_ne_bot hI),
    Submodule.map_le_iff_le_comap] at h
  have hmem : algebraMap (𝓞 F) F (Module.finrank F L : 𝓞 F) ∈
      (I : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [← inv_inv (I : FractionalIdeal (𝓞 F)⁰ F),
      mem_inv_iff (inv_ne_zero (coeIdeal_ne_zero.mpr hI))]
    intro x hx
    have hy : algebraMap F L x ∈
        (I.map (algebraMap (𝓞 F) (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L)⁻¹ := by
      rw [← extendedHom_coeIdeal_eq_map (K := F), ← map_inv₀, ← mem_coe,
        coe_extendedHom_eq_span]
      exact Submodule.subset_span ⟨x, hx, rfl⟩
    have ht : Algebra.trace F L (algebraMap F L x) ∈ (1 : Submodule (𝓞 F) F) := h hy
    rw [Algebra.trace_algebraMap, nsmul_eq_mul,
      ← FractionalIdeal.coe_one (S := (𝓞 F)⁰), mem_coe] at ht
    rw [map_natCast]
    exact ht
  obtain ⟨z, hz, he⟩ := (mem_coeIdeal _).mp hmem
  exact (IsFractionRing.injective (𝓞 F) F he) ▸ hz

open FractionalIdeal in
/-- Transport divisibility of the different along a field automorphism, using trace invariance. -/
private theorem different_le_smul (σ : Gal(L/F)) {J : Ideal (𝓞 L)} (hJ : J ≠ ⊥)
    (h : differentIdeal (𝓞 F) (𝓞 L) ≤ J) : differentIdeal (𝓞 F) (𝓞 L) ≤ σ • J := by
  have hσJ : σ • J ≠ ⊥ := by
    rw [← Ideal.smul_bot (R := 𝓞 L) σ]
    exact fun e => hJ (MulAction.injective σ e)
  rw [differentialIdeal_le_iff (K := F) (L := L) hJ,
    Submodule.map_le_iff_le_comap] at h
  rw [differentialIdeal_le_iff (K := F) (L := L) hσJ,
    Submodule.map_le_iff_le_comap]
  intro x hx
  rw [Submodule.restrictScalars_mem, mem_coe, mem_inv_iff (coeIdeal_ne_zero.mpr hσJ)] at hx
  rw [Submodule.mem_comap, LinearMap.coe_restrictScalars,
    ← Algebra.trace_eq_of_algEquiv σ.symm]
  suffices hy : σ.symm x ∈ (J : FractionalIdeal (𝓞 L)⁰ L)⁻¹ from h hy
  rw [mem_inv_iff (coeIdeal_ne_zero.mpr hJ)]
  intro y hy
  obtain ⟨z, hz, rfl⟩ := (mem_coeIdeal _).mp hy
  obtain ⟨w, hw⟩ := (mem_one_iff _).mp
    (hx _ (mem_coeIdeal_of_mem _ (Ideal.smul_mem_pointwise_smul σ _ _ hz)))
  refine (mem_one_iff _).mpr ⟨σ⁻¹ • w, ?_⟩
  change σ.symm (algebraMap (𝓞 L) L w) = _
  rw [hw, map_mul]
  exact congrArg (σ.symm x * ·) (σ.symm_apply_apply (algebraMap (𝓞 L) L z))

attribute [local instance] FractionRing.liftAlgebra

/-- Descend a multiple of the ramification index in the exponent of the different. -/
private theorem degree_mem_of_different_le_pow [IsGalois F L]
    (v : HeightOneSpectrum (𝓞 F)) (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver v.asIdeal]
    (k : ℕ) (h : differentIdeal (𝓞 F) (𝓞 L) ≤ P ^ (P.ramificationIdx (𝓞 F) * k)) :
    (Module.finrank F L : 𝓞 F) ∈ v.asIdeal ^ k := by
  classical
  have hP : P ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver v.ne_bot ⟨inferInstance, inferInstance⟩
  apply degree_mem_of_different_le_map (pow_ne_zero _ v.ne_bot)
  rw [Ideal.map_pow, Ideal.map_algebraMap_eq_finsetProd_pow v.ne_bot,
    ← Finset.prod_set_coe, ← Finset.prod_pow, Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · refine le_iInf fun Q => le_iInf fun _ => ?_
    have : Q.val.IsPrime := Q.property.1
    have : Q.val.LiesOver v.asIdeal := Q.property.2
    obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal P Q.val Gal(L/F)
    have hh := different_le_smul σ (pow_ne_zero _ hP) h
    rw [Ideal.pointwise_smul_def, Ideal.map_pow, ← Ideal.pointwise_smul_def, hσ,
      Ideal.ramificationIdx_eq_of_isGaloisGroup v.asIdeal P Q.val Gal(L/F), pow_mul] at hh
    exact hh
  · intro Q _ R _ hne
    have : Q.val.IsMaximal := Q.property.1.isMaximal (Ideal.ne_bot_of_mem_primesOver v.ne_bot Q.property)
    have : R.val.IsMaximal := R.property.1.isMaximal (Ideal.ne_bot_of_mem_primesOver v.ne_bot R.property)
    exact (Ideal.isCoprime_of_isMaximal (show Q.val ≠ R.val from mt Subtype.ext hne)).pow.pow

/-- For a Galois extension of degree at most `N`, the relative different divides the
extension of `N!` times the product of the allowed primes. -/
private theorem map_le_different [IsGalois F L] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (N : ℕ) (hN : Module.finrank F L ≤ N)
    (hu : ∀ w : HeightOneSpectrum (𝓞 L), w.under (𝓞 F) ∉ S →
      w.asIdeal.ramificationIdx (𝓞 F) = 1) :
    (Ideal.span {(Nat.factorial N : 𝓞 F)} * ∏ v ∈ S, v.asIdeal).map
        (algebraMap (𝓞 F) (𝓞 L)) ≤ differentIdeal (𝓞 F) (𝓞 L) := by
  classical
  let D := differentIdeal (𝓞 F) (𝓞 L)
  let A := Ideal.span {(Nat.factorial N : 𝓞 F)}
  have hA : A ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast Nat.factorial_ne_zero N)
  have hD : D ≠ ⊥ := differentIdeal_ne_bot
  change (A * ∏ v ∈ S, v.asIdeal).map (algebraMap (𝓞 F) (𝓞 L)) ≤ D
  rw [← Ideal.iInf_maxPowDividing_eq hD]
  refine le_iInf fun w => ?_
  rw [maxPowDividing_eq_pow_multiplicity hD]
  let v := w.under (𝓞 F)
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  by_cases hv : v ∈ S
  · let k := multiplicity v.asIdeal A + 1
    have hlt : multiplicity w.asIdeal D < w.asIdeal.ramificationIdx (𝓞 F) * k := by
      by_contra! h
      have hd := degree_mem_of_different_le_pow v w.asIdeal k
        (Ideal.dvd_iff_le.mp (pow_dvd_of_le_multiplicity h))
      have hdiv : (Module.finrank F L : 𝓞 F) ∣ (Nat.factorial N : 𝓞 F) := by
        exact Nat.cast_dvd_cast (Nat.dvd_factorial Module.finrank_pos hN)
      have hfin : FiniteMultiplicity v.asIdeal A :=
        .of_prime_left (Ideal.prime_iff_isPrime v.ne_bot |>.mpr v.isPrime) hA
      exact hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
        (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr
          ((v.asIdeal ^ k).mem_of_dvd hdiv hd)))
    have hbase : A * ∏ u ∈ S, u.asIdeal ≤ v.asIdeal ^ k := by
      dsimp only [k]
      rw [pow_succ]
      exact Ideal.mul_mono (Ideal.dvd_iff_le.mp (pow_multiplicity_dvd _ _))
        (Ideal.dvd_iff_le.mp (Finset.dvd_prod_of_mem _ hv))
    refine (Ideal.map_mono (f := algebraMap (𝓞 F) (𝓞 L)) hbase).trans ?_
    rw [Ideal.map_pow]
    refine le_trans ?_ (Ideal.pow_le_pow_right hlt.le)
    rw [pow_mul, ← Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot]
    exact Ideal.dvd_iff_le.mp (pow_dvd_pow_of_dvd (Ideal.dvd_iff_le.mpr
      Ideal.le_pow_ramificationIdx') k)
  · have hnd : ¬ w.asIdeal ∣ D := not_dvd_differentIdeal_iff.mpr
      (Ideal.ramificationIdx_eq_one_iff.mp (hu w hv))
    rw [multiplicity_eq_zero_of_not_dvd hnd, pow_zero, Ideal.one_eq_top]
    exact le_top

/-- An absolute discriminant bound depending only on the ground field, the allowed
finite places and the bound on the relative degree. -/
theorem exists_discr_bound_of_ramification (F : Type u) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (N : ℕ) :
    ∃ B : ℕ, ∀ (L : Type u) [Field L] [NumberField L] [Algebra F L] [IsGalois F L],
      Module.finrank F L ≤ N → (∀ w : HeightOneSpectrum (𝓞 L), w.under (𝓞 F) ∉ S →
        w.asIdeal.ramificationIdx (𝓞 F) = 1) → |discr L| ≤ (B : ℤ) := by
  let I := Ideal.span {(Nat.factorial N : 𝓞 F)} * ∏ v ∈ S, v.asIdeal
  have hI : I ≠ 0 := mul_ne_zero
    (Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast Nat.factorial_ne_zero N))
    (Finset.prod_ne_zero_iff.mpr fun v _ => v.ne_bot)
  have hnorm : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI)
  refine ⟨(Ideal.absNorm I * (discr F).natAbs) ^ N, ?_⟩
  intro L _ _ _ _ hN hu
  have hd := Ideal.absNorm_dvd_absNorm_of_le (map_le_different S N hN hu)
  rw [Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L] at hd
  rw [← Int.natCast_natAbs, Int.ofNat_le,
    natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)]
  calc
    _ ≤ Ideal.absNorm I ^ Module.finrank F L * (discr F).natAbs ^ Module.finrank F L :=
      Nat.mul_le_mul_right _ (Nat.le_of_dvd (pow_pos hnorm _) hd)
    _ = (Ideal.absNorm I * (discr F).natAbs) ^ Module.finrank F L := (mul_pow _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (Nat.mul_pos hnorm (Int.natAbs_pos.mpr (discr_ne_zero F))) hN

end Langlands.Stabilization.Ordinary
