import Langlands.GaloisCohomology.Global.BrauerSequence.QuadraticComplexSplitting
import Langlands.Global.AdelicFunctoriality.LocalDegree
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.PrimitiveElement

/-! # Quadratic auxiliary fields for local splitting over a cubic field -/

noncomputable section

universe u

namespace Langlands.GaloisCohomology

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Polynomial
open Langlands.Global.AdelicFunctoriality
open scoped NumberField FiniteExtension

private def quadraticPolynomial {R : Type*} [CommRing R] (a b : R) : R[X] :=
  X ^ 2 + (C a * X + C b)

private theorem quadraticPolynomial_degree {R : Type*} [CommRing R] [Nontrivial R]
    (a b : R) : (quadraticPolynomial a b).degree = 2 := by
  have h : (C a * X + C b).degree < 2 := by
    apply lt_of_le_of_lt (degree_add_le _ _)
    refine max_lt ?_ (degree_C_le.trans_lt (by norm_num))
    exact (degree_C_mul_X_le a).trans_lt (by norm_num)
  have h' : (C a * X + C b).degree < (X ^ 2 : R[X]).degree := by
    simpa only [degree_X_pow, Nat.cast_ofNat] using h
  simp [quadraticPolynomial, degree_add_eq_left_of_degree_lt h', degree_X_pow]

private theorem quadraticPolynomial_monic {R : Type*} [CommRing R] [Nontrivial R]
    (a b : R) : (quadraticPolynomial a b).Monic := by
  refine monic_X_pow_add ((degree_add_le _ _).trans_lt (max_lt ?_ ?_))
  · exact (degree_C_mul_X_le a).trans_lt (by norm_num)
  · exact degree_C_le.trans_lt (by norm_num)

private theorem quadraticPolynomial_natDegree {R : Type*} [CommRing R] [Nontrivial R]
    (a b : R) : (quadraticPolynomial a b).natDegree = 2 :=
  natDegree_eq_of_degree_eq_some (quadraticPolynomial_degree a b)

private theorem exists_irreducible_quadraticPolynomial (k : Type*) [Field k] [Finite k] :
    ∃ a b : k, Irreducible (quadraticPolynomial a b) := by
  obtain ⟨p, hp⟩ := CharP.exists k
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  let L := FiniteField.Extension k p 2
  obtain ⟨x, hx⟩ := Field.exists_primitive_element_of_finite_top k L
  have hi : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  have hdeg : (minpoly k x).natDegree = 2 := by
    rw [← IntermediateField.adjoin.finrank hi, hx, IntermediateField.finrank_top']
    exact FiniteField.finrank_extension k p 2
  have hpoly : minpoly k x =
      quadraticPolynomial ((minpoly k x).coeff 1) ((minpoly k x).coeff 0) := by
    rw [(minpoly.monic hi).as_sum, hdeg]
    simp [quadraticPolynomial, Finset.sum_range_succ, add_comm]
  exact ⟨_, _, hpoly ▸ minpoly.irreducible hi⟩

section Places

variable {F L : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]

private theorem two_dvd_ramification_of_quadratic_root {a b : 𝓞 F} (z : 𝓞 L)
    (ha : a ∈ v.asIdeal ^ 2) (hb : v.intValuation b = WithZero.exp (-1 : ℤ))
    (hz : z ^ 2 + (algebraMap (𝓞 F) (𝓞 L) a * z + algebraMap (𝓞 F) (𝓞 L) b) = 0) :
    2 ∣ w.asIdeal.ramificationIdx (𝓞 F) := by
  let e := w.asIdeal.ramificationIdx (𝓞 F)
  have he : 0 < e := Ideal.ramificationIdx_pos (𝓞 F) w.asIdeal
  have hwa :
      w.intValuation (algebraMap (𝓞 F) (𝓞 L) a) ≤ WithZero.exp (-(2 * (e : ℤ))) := by
    rw [← intValuation_liesOver v w]
    simpa [e, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_comm] using
      pow_le_pow_left₀ zero_le ((v.intValuation_le_pow_iff_mem a 2).mpr ha) e
  have hwb :
      w.intValuation (algebraMap (𝓞 F) (𝓞 L) b) = WithZero.exp (-(e : ℤ)) := by
    rw [← intValuation_liesOver v w, hb, ← WithZero.exp_nsmul]
    simp [e]
  have hlt : w.intValuation (algebraMap (𝓞 F) (𝓞 L) a * z) <
      w.intValuation (algebraMap (𝓞 F) (𝓞 L) b) := by
    rw [map_mul, hwb]
    calc
      _ ≤ w.intValuation (algebraMap (𝓞 F) (𝓞 L) a) :=
        mul_le_of_le_one_right zero_le (w.intValuation_le_one z)
      _ ≤ _ := hwa
      _ < _ := by rw [WithZero.exp_lt_exp]; omega
  have hval : w.intValuation z ^ 2 = WithZero.exp (-(e : ℤ)) := by
    have hroot : z ^ 2 = -(algebraMap (𝓞 F) (𝓞 L) a * z + algebraMap (𝓞 F) (𝓞 L) b) :=
      eq_neg_of_add_eq_zero_left hz
    rw [← map_pow, hroot, Valuation.map_neg, Valuation.map_add_eq_of_lt_right _ hlt, hwb]
  have hn : w.intValuation z ≠ 0 := by
    intro h
    simp [h] at hval
    exact WithZero.exp_ne_zero hval.symm
  obtain ⟨i, hi⟩ := WithZero.ne_zero_iff_exists.mp hn
  rw [← hi, ← WithZero.coe_pow] at hval
  have hd := congrArg Multiplicative.toAdd (WithZero.coe_injective hval)
  change (2 : ℕ) • i.toAdd = -(e : ℤ) at hd
  rw [nsmul_eq_mul] at hd
  omega

set_option maxHeartbeats 600000 in
private theorem two_dvd_inertia_of_quadratic_root {a b : 𝓞 F} (z : 𝓞 L)
    (hirr : Irreducible (quadraticPolynomial (Ideal.Quotient.mk v.asIdeal a)
      (Ideal.Quotient.mk v.asIdeal b)))
    (hz : z ^ 2 + (algebraMap (𝓞 F) (𝓞 L) a * z + algebraMap (𝓞 F) (𝓞 L) b) = 0) :
    2 ∣ w.asIdeal.inertiaDeg (𝓞 F) := by
  let k := 𝓞 F ⧸ v.asIdeal
  let m := 𝓞 L ⧸ w.asIdeal
  let : Field k := Ideal.Quotient.field v.asIdeal
  let : Field m := Ideal.Quotient.field w.asIdeal
  let y : m := Ideal.Quotient.mk w.asIdeal z
  let p : k[X] := quadraticPolynomial (Ideal.Quotient.mk v.asIdeal a)
    (Ideal.Quotient.mk v.asIdeal b)
  have hy : aeval y p = 0 := by
    have h := congrArg (Ideal.Quotient.mk w.asIdeal) hz
    change aeval (Ideal.Quotient.mk w.asIdeal z)
      (quadraticPolynomial (Ideal.Quotient.mk v.asIdeal a) (Ideal.Quotient.mk v.asIdeal b)) = 0
    simpa only [quadraticPolynomial, map_add, map_mul, map_pow, aeval_X, aeval_C,
      Ideal.Quotient.algebraMap_mk_of_liesOver w.asIdeal v.asIdeal, map_zero] using h
  have heq : p = minpoly k y :=
    minpoly.eq_of_irreducible_of_monic (A := k) (B := m) (x := y) (p := p) hirr hy
      (quadraticPolynomial_monic _ _)
  rw [Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal w.asIdeal, ← quadraticPolynomial_natDegree
    (Ideal.Quotient.mk v.asIdeal a) (Ideal.Quotient.mk v.asIdeal b)]
  change p.natDegree ∣ Module.finrank k m
  rw [heq]
  exact minpoly.degree_dvd (Algebra.IsIntegral.isIntegral y)

end Places

section Cubic

variable {F B : Type u} [Field F] [NumberField F] [Field B] [NumberField B] [Algebra F B]

private theorem odd_inertia_of_even_ramification (hB : Module.finrank F B = 3)
    (v : HeightOneSpectrum (𝓞 F))
    (hram : ∃ w : FinitePlacesAbove B v, Even (w.1.asIdeal.ramificationIdx (𝓞 F))) :
    ∀ w : FinitePlacesAbove B v, Odd (w.1.asIdeal.inertiaDeg (𝓞 F)) := by
  classical
  let e (w : FinitePlacesAbove B v) := w.1.asIdeal.ramificationIdx (𝓞 F)
  let f (w : FinitePlacesAbove B v) := w.1.asIdeal.inertiaDeg (𝓞 F)
  have he (w) : 0 < e w := Ideal.ramificationIdx_pos (𝓞 F) w.1.asIdeal
  have hf (w) : 0 < f w := Ideal.inertiaDeg_pos w.1.asIdeal (𝓞 F)
  have hsum : ∑ w : FinitePlacesAbove B v, e w * f w = 3 :=
    (finitePlacesAbove_sum_ramification_inertia (L := B) v).trans hB
  obtain ⟨s, hs⟩ := hram
  intro w
  by_contra hodd
  have hes : 2 ≤ e s := Nat.le_of_dvd (he s) hs.two_dvd
  have hfw : 2 ≤ f w := Nat.le_of_dvd (hf w) (Nat.not_odd_iff_even.mp hodd).two_dvd
  by_cases hsw : s = w
  · subst s
    have h4 : 4 ≤ e w * f w := Nat.mul_le_mul hes hfw
    have h3 : e w * f w ≤ 3 := hsum ▸ Finset.single_le_sum
      (f := fun q => e q * f q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
    omega
  · have h3 : e s * f s + e w * f w ≤ 3 := by
      have hle := Finset.sum_le_sum_of_subset (f := fun q => e q * f q)
        (Finset.subset_univ ({s, w} : Finset (FinitePlacesAbove B v)))
      simpa [hsw, hsum] using hle
    have hs2 : 2 ≤ e s * f s := by simpa using Nat.mul_le_mul hes (hf s)
    have hw2 : 2 ≤ e w * f w := by simpa using Nat.mul_le_mul (he w) hfw
    omega

private theorem exists_quadratic_coefficients
    (T : Finset (HeightOneSpectrum (𝓞 F))) (ramify : HeightOneSpectrum (𝓞 F) → Prop) :
    ∃ a b : 𝓞 F, ∀ v ∈ T,
      (ramify v → a ∈ v.asIdeal ^ 2 ∧ v.intValuation b = WithZero.exp (-1 : ℤ)) ∧
      (¬ ramify v → Irreducible (quadraticPolynomial (Ideal.Quotient.mk v.asIdeal a)
        (Ideal.Quotient.mk v.asIdeal b))) := by
  classical
  have hlocal (v : HeightOneSpectrum (𝓞 F)) : ∃ a b : 𝓞 F,
      (ramify v → a = 0 ∧ v.intValuation b = WithZero.exp (-1 : ℤ)) ∧
      (¬ ramify v → Irreducible (quadraticPolynomial (Ideal.Quotient.mk v.asIdeal a)
        (Ideal.Quotient.mk v.asIdeal b))) := by
    by_cases hr : ramify v
    · obtain ⟨b, hb⟩ := v.intValuation_exists_uniformizer
      exact ⟨0, b, fun _ => ⟨rfl, hb⟩, fun h => (h hr).elim⟩
    · let : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
      obtain ⟨a, b, hab⟩ := exists_irreducible_quadraticPolynomial (𝓞 F ⧸ v.asIdeal)
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact ⟨a, b, fun h => (hr h).elim, fun _ => hab⟩
  choose av bv hv using hlocal
  have hcrt (x : HeightOneSpectrum (𝓞 F) → 𝓞 F) :
      ∃ y, ∀ v ∈ T, y - x v ∈ v.asIdeal ^ 2 :=
    IsDedekindDomain.exists_forall_sub_mem_ideal (s := T)
      (fun v => v.asIdeal) (fun _ => 2)
      (fun v _ => Ideal.prime_of_isPrime v.ne_bot v.isPrime)
      (fun v _ w _ h hvw => h (HeightOneSpectrum.ext hvw)) (fun v => x v.1)
  obtain ⟨a, ha⟩ := hcrt av
  obtain ⟨b, hb⟩ := hcrt bv
  refine ⟨a, b, fun v hvt => ⟨fun hr => ?_, fun hr => ?_⟩⟩
  · obtain ⟨h0, hπ⟩ := (hv v).1 hr
    exact ⟨by simpa [h0] using ha v hvt, intValuation_eq_of_sub_mem v hπ (hb v hvt)⟩
  · have ha' := (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := v.asIdeal) a (av v)).mpr
        (Ideal.pow_le_self (by decide : 2 ≠ 0) (ha v hvt))
    have hb' := (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := v.asIdeal) b (bv v)).mpr
        (Ideal.pow_le_self (by decide : 2 ≠ 0) (hb v hvt))
    rw [ha', hb']
    exact (hv v).2 hr

/-- Given a finite set of finite places of the base of a cubic extension of number
fields, a quadratic auxiliary field forces even local degrees over the cubic field at
all finite places above that set, in every common number field extension. Archimedean
places are not covered. -/
def CubicPlaceQuadraticAuxiliaryStatement : Prop :=
  ∀ (F B : Type u) [Field F] [NumberField F] [Field B] [NumberField B] [Algebra F B],
    Module.finrank F B = 3 →
    ∀ T : Finset (HeightOneSpectrum (𝓞 F)),
      ∃ E : IntermediateField F (SeparableClosure F), Module.finrank F E = 2 ∧
        ∀ (M : Type u) [Field M] [NumberField M] [Algebra F M] [Algebra B M]
          [Algebra E M] [IsScalarTower F B M] [IsScalarTower F E M]
          (v : HeightOneSpectrum (𝓞 F)) (_ : v ∈ T)
          (w : HeightOneSpectrum (𝓞 B)) [w.asIdeal.LiesOver v.asIdeal]
          (q : HeightOneSpectrum (𝓞 M)) [q.asIdeal.LiesOver w.asIdeal],
          2 ∣ Module.finrank (w.adicCompletion B) (q.adicCompletion M)

set_option maxHeartbeats 1000000 in
/-- Choose an Eisenstein or residually irreducible quadratic at each of the prescribed
finite base places, according to the ramification indices in the cubic extension. -/
theorem cubicPlaceQuadraticAuxiliary : CubicPlaceQuadraticAuxiliaryStatement.{u} := by
  intro F B _ _ _ _ _ hB S
  classical
  obtain ⟨v₀⟩ := nonempty_heightOneSpectrum F
  let T := insert v₀ S
  let ramify (v : HeightOneSpectrum (𝓞 F)) :=
    ∀ w : FinitePlacesAbove B v, Odd (w.1.asIdeal.ramificationIdx (𝓞 F))
  obtain ⟨a, b, hab⟩ := exists_quadratic_coefficients T ramify
  have hinj : Function.Injective (algebraMap (𝓞 F) (SeparableClosure F)) := by
    rw [IsScalarTower.algebraMap_eq (𝓞 F) F (SeparableClosure F)]
    exact (algebraMap F (SeparableClosure F)).injective.comp RingOfIntegers.coe_injective
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective
    (k := SeparableClosure F) hinj
    (quadraticPolynomial a b) (by rw [quadraticPolynomial_degree]; decide)
  let E := IntermediateField.adjoin F {x}
  let y : E := ⟨x, IntermediateField.mem_adjoin_simple_self F x⟩
  have : IsScalarTower (𝓞 F) E (SeparableClosure F) := IsScalarTower.of_algebraMap_eq' rfl
  have hy : aeval y (quadraticPolynomial a b) = 0 := by
    apply (algebraMap E (SeparableClosure F)).injective
    rw [map_zero]
    exact (Polynomial.aeval_algHom_apply
      (IsScalarTower.toAlgHom (𝓞 F) E (SeparableClosure F)) y _).symm.trans hx
  have hix : IsIntegral (𝓞 F) x := ⟨_, quadraticPolynomial_monic _ _, hx⟩
  have hxF := hix.tower_top (A := F)
  have hdeg : Module.finrank F E ≤ 2 := by
    rw [IntermediateField.adjoin.finrank hxF]
    have heq : aeval x ((quadraticPolynomial a b).map (algebraMap (𝓞 F) F)) = 0 := by
      rwa [aeval_map_algebraMap]
    have hm := natDegree_le_of_dvd (minpoly.dvd F x heq)
      ((quadraticPolynomial_monic a b).map (algebraMap (𝓞 F) F)).ne_zero
    rwa [natDegree_map_eq_of_injective RingOfIntegers.coe_injective,
      quadraticPolynomial_natDegree] at hm
  let : FiniteDimensional F E := Module.finite_of_finrank_pos (by
    rw [IntermediateField.adjoin.finrank hxF]
    exact minpoly.natDegree_pos hxF)
  let : NumberField E := NumberField.of_module_finite F E
  obtain ⟨z, hz⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 E) (R := 𝓞 F) (B := E)).mp
    (show IsIntegral (𝓞 F) y from ⟨_, quadraticPolynomial_monic _ _, hy⟩)
  have hzEq : z ^ 2 + (algebraMap (𝓞 F) (𝓞 E) a * z + algebraMap (𝓞 F) (𝓞 E) b) = 0 := by
    apply (RingOfIntegers.coe_injective (K := E))
    simpa only [map_pow, map_add, map_mul, map_zero, hz,
      IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E, quadraticPolynomial, aeval_X, aeval_C]
      using hy
  have hlocal (M : Type u) [Field M] [NumberField M] [Algebra F M]
      [Algebra E M] [IsScalarTower F E M] (v : HeightOneSpectrum (𝓞 F)) (hv : v ∈ T)
      (q : HeightOneSpectrum (𝓞 M)) [q.asIdeal.LiesOver v.asIdeal] :
      (ramify v → 2 ∣ q.asIdeal.ramificationIdx (𝓞 F)) ∧
      (¬ ramify v → 2 ∣ q.asIdeal.inertiaDeg (𝓞 F)) := by
    have hzM : (algebraMap (𝓞 E) (𝓞 M) z) ^ 2 +
        (algebraMap (𝓞 F) (𝓞 M) a * algebraMap (𝓞 E) (𝓞 M) z +
          algebraMap (𝓞 F) (𝓞 M) b) = 0 := by
      simpa only [map_pow, map_add, map_mul, map_zero,
        ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) (𝓞 M)] using
        congrArg (algebraMap (𝓞 E) (𝓞 M)) hzEq
    exact ⟨fun hr => two_dvd_ramification_of_quadratic_root v q _ ((hab v hv).1 hr).1
        ((hab v hv).1 hr).2 hzM,
      fun hr => two_dvd_inertia_of_quadratic_root v q _ ((hab v hv).2 hr) hzM⟩
  have hdeg' : 2 ≤ Module.finrank F E := by
    obtain ⟨w, hw⟩ := exists_place_above (L := E) v₀
    have hdvd : 2 ∣ Module.finrank (v₀.adicCompletion F) (w.adicCompletion E) := by
      have h := hlocal E v₀ (Finset.mem_insert_self _ _) w
      rw [localDegree_eq]
      by_cases hr : ramify v₀
      · exact (h.1 hr).trans (dvd_mul_right _ _)
      · exact (h.2 hr).trans (dvd_mul_left _ _)
    have hle := finiteLocalDegree_sum_le (L := E) v₀
    have hwle : Module.finrank (v₀.adicCompletion F) (w.adicCompletion E) ≤ _ :=
      Finset.single_le_sum (f := fun q : FinitePlacesAbove E v₀ =>
        Module.finrank (v₀.adicCompletion F) (q.1.adicCompletion E))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨w, hw⟩)
    exact (Nat.le_of_dvd Module.finrank_pos hdvd).trans (hwle.trans hle)
  refine ⟨E, Nat.le_antisymm hdeg hdeg', ?_⟩
  intro M _ _ _ _ _ _ _ v hv w hw q hq
  have : q.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.trans q.asIdeal w.asIdeal v.asIdeal
  have h := hlocal M v (Finset.mem_insert_of_mem hv) q
  rw [localDegree_eq]
  by_cases hr : ramify v
  · have hdvd := h.1 hr
    rw [Ideal.ramificationIdx_tower (R := 𝓞 F) w.asIdeal q.asIdeal] at hdvd
    have hodd := hr ⟨w, hw⟩
    exact ((Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat).dvd_of_dvd_mul_left
      hdvd).trans (dvd_mul_right _ _)
  · have hdvd := h.2 hr
    rw [Ideal.inertiaDeg_tower (R := 𝓞 F) w.asIdeal q.asIdeal] at hdvd
    have hram : ∃ p : FinitePlacesAbove B v, Even (p.1.asIdeal.ramificationIdx (𝓞 F)) := by
      simpa [ramify, Nat.not_odd_iff_even] using hr
    have hodd := odd_inertia_of_even_ramification hB v hram ⟨w, hw⟩
    exact ((Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat).dvd_of_dvd_mul_left
      hdvd).trans (dvd_mul_left _ _)

end Cubic

end Langlands.GaloisCohomology
