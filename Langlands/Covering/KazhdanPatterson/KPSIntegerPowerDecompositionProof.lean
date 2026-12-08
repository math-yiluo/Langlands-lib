import Langlands.Global.Factors.HeckeDivisorClasses
import Langlands.Covering.KazhdanPatterson.KPSIntegerPowerDecompositionStatement

/-!
# The S-integer factorization for the rank-two inducing torus

This module proves `KPSIntegerPowerDecompositionStatement`. Orders at finite places are the
coefficients of `HeckeDivisor.principalDivisor`. When the ring of `S`-integers is a principal
ideal domain, each finite place `v ∉ S` has an element of order one at `v` and order zero at
every other place outside `S`: a generator of the ideal of `S`-integers of positive order at `v`.
For `a` whose orders outside `S` are divisible by `n`, a product `b` of powers of these elements
has, at each place outside `S`, the order of `a` divided by `n`; then `a / b ^ n` is an `S`-unit.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.KazhdanPatterson

open Langlands.Global
open Langlands.ClassFieldTheory.Global
open Langlands.Global.Arithmetic.SUnitIndex (sUnits)
open Langlands.Global.HeckeDivisor (principalDivisor principalDivisor_mul)
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField

universe u

namespace SIntegerPowerDecomposition

variable {K : Type u} [Field K] [NumberField K]

/-- The `v`-adic valuation of a field unit is `exp (-ord_v)`, with `ord_v` the coefficient of
its principal divisor. -/
theorem valuation_eq_exp_neg_principalDivisor (v : FinitePlace K) (a : Kˣ) :
    v.valuation K (a : K) = WithZero.exp (-principalDivisor a v) := by
  have hv := valued_units v
    (ideleCoordinate v (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K a))
  rw [ideleCoordinate_unitEmbedding] at hv
  have hc : Valued.v (algebraMap K (v.adicCompletion K) (a : K)) = v.valuation K (a : K) := by
    simpa only [algebraMap_adicCompletion, Function.comp_apply, Algebra.algebraMap_self,
      RingHom.id_apply] using (valuedAdicCompletion_eq_valuation' (v := v) (a : K))
  rw [← hc, hv]
  congr 1
  simp [principalDivisor, ideleOrder]

/-- A field unit is `v`-integral exactly when its order at `v` is nonnegative. -/
theorem valuation_le_one_iff_principalDivisor_nonneg (v : FinitePlace K) (a : Kˣ) :
    v.valuation K (a : K) ≤ 1 ↔ 0 ≤ principalDivisor a v := by
  rw [valuation_eq_exp_neg_principalDivisor, ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

/-- A field unit has valuation `< 1` at `v` exactly when its order at `v` is positive. -/
theorem valuation_lt_one_iff_principalDivisor_pos (v : FinitePlace K) (a : Kˣ) :
    v.valuation K (a : K) < 1 ↔ 0 < principalDivisor a v := by
  rw [valuation_eq_exp_neg_principalDivisor, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

/-- A field unit is a `v`-adic unit exactly when its order at `v` is zero. -/
theorem valuation_eq_one_iff_principalDivisor_eq_zero (v : FinitePlace K) (a : Kˣ) :
    v.valuation K (a : K) = 1 ↔ principalDivisor a v = 0 := by
  rw [valuation_eq_exp_neg_principalDivisor, ← WithZero.exp_zero, WithZero.exp_inj]
  omega

/-- The principal divisor as a homomorphism to multiplicatively written divisors. -/
def principalDivisorHom : Kˣ →* Multiplicative (FinitePlaceDivisor K) where
  toFun a := Multiplicative.ofAdd (principalDivisor a)
  map_one' := by simp
  map_mul' a b := by simp [principalDivisor_mul]

/-- The principal divisor of an integer power. -/
theorem principalDivisor_zpow (a : Kˣ) (k : ℤ) :
    principalDivisor (a ^ k) = k • principalDivisor a := by
  have h := map_zpow (principalDivisorHom (K := K)) a k
  exact congrArg Multiplicative.toAdd h

/-- The principal divisor of a natural power. -/
theorem principalDivisor_pow (a : Kˣ) (k : ℕ) :
    principalDivisor (a ^ k) = k • principalDivisor a := by
  have h := map_pow (principalDivisorHom (K := K)) a k
  exact congrArg Multiplicative.toAdd h

/-- The principal divisor of a finite product. -/
theorem principalDivisor_prod {ι : Type*} (s : Finset ι) (f : ι → Kˣ) :
    principalDivisor (∏ i ∈ s, f i) = ∑ i ∈ s, principalDivisor (f i) := by
  have h := map_prod (principalDivisorHom (K := K)) f s
  exact congrArg Multiplicative.toAdd h

/-- `S`-units are the field units of order zero at every finite place outside `S`. -/
theorem mem_sUnits_iff (S : Finset (FinitePlace K)) (a : Kˣ) :
    a ∈ sUnits K S ↔ ∀ v ∉ S, principalDivisor a v = 0 := by
  change (∀ v, v ∉ (S : Set (FinitePlace K)) → v.valuation K (a : K) = 1) ↔ _
  simp only [Finset.mem_coe, valuation_eq_one_iff_principalDivisor_eq_zero]

variable (S : Finset (FinitePlace K))

/-- The ring of `S`-integers of `K`. -/
local notation "𝓞S" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

/-- A nonzero `S`-integer has nonnegative order at every finite place outside `S`. -/
theorem principalDivisor_nonneg_of_mem {x : K} (hx : x ∈ 𝓞S) (hx0 : x ≠ 0)
    {w : FinitePlace K} (hw : w ∉ S) : 0 ≤ principalDivisor (Units.mk0 x hx0) w :=
  (valuation_le_one_iff_principalDivisor_nonneg w _).1 (hx w hw)

/-- If `x = c g` with `c` an `S`-integer, then the order of `g` at a place outside `S` is at
most that of `x`. -/
theorem principalDivisor_le_of_eq_mul {x c g : K} (hc : c ∈ 𝓞S) (hx0 : x ≠ 0) (hg0 : g ≠ 0)
    (hxcg : x = c * g) {w : FinitePlace K} (hw : w ∉ S) :
    principalDivisor (Units.mk0 g hg0) w ≤ principalDivisor (Units.mk0 x hx0) w := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hx0 (by simpa using hxcg)
  have hunit : Units.mk0 x hx0 = Units.mk0 c hc0 * Units.mk0 g hg0 := Units.ext hxcg
  rw [hunit, principalDivisor_mul, Finsupp.add_apply]
  have := principalDivisor_nonneg_of_mem S hc hc0 hw
  omega

/-- The ideal of `S`-integers of positive order at a finite place `v ∉ S`. -/
def placeIdeal {v : FinitePlace K} (hv : v ∉ S) : Ideal 𝓞S where
  carrier := {x | v.valuation K (x : K) < 1}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, Subalgebra.coe_add] at hx hy ⊢
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, map_mul] at hx ⊢
    calc v.valuation K (c : K) * v.valuation K (x : K) ≤ 1 * v.valuation K (x : K) :=
          mul_le_mul_left (c.2 v hv) _
      _ < 1 := by rwa [one_mul]

/-- If the `S`-integers form a principal ideal domain, each finite place `v ∉ S` carries an
element of order one at `v` and of order zero at every other finite place outside `S`. -/
theorem exists_principalDivisor_eq_single (hS : IsPrincipalIdealRing 𝓞S)
    {v : FinitePlace K} (hv : v ∉ S) :
    ∃ π : Kˣ, principalDivisor π v = 1 ∧ ∀ w ∉ S, w ≠ v → principalDivisor π w = 0 := by
  let P := placeIdeal S hv
  let g : 𝓞S := Submodule.IsPrincipal.generator P
  have hmem : ∀ x : 𝓞S, x ∈ P ↔ v.valuation K (x : K) < 1 := fun _ => Iff.rfl
  have hdvd : ∀ x : 𝓞S, x ∈ P → ∃ c : 𝓞S, (x : K) = (c : K) * (g : K) := by
    intro x hx
    obtain ⟨c, hc⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator P).1 hx
    exact ⟨c, by rw [hc]; rfl⟩
  have hgP : g ∈ P := Submodule.IsPrincipal.generator_mem P
  -- An element of `𝓞 K` of order one at `v`.
  obtain ⟨r, hr⟩ := v.intValuation_exists_uniformizer
  let r' : 𝓞S := ⟨algebraMap (𝓞 K) K r, (Set.integer (R := 𝓞 K)
    (S : Set (FinitePlace K)) K).algebraMap_mem r⟩
  have hr'val : v.valuation K (r' : K) = WithZero.exp (-1 : ℤ) := by
    change v.valuation K (algebraMap (𝓞 K) K r) = _
    rw [valuation_of_algebraMap, hr]
  have hr'0 : (r' : K) ≠ 0 := by
    intro h
    rw [h, map_zero] at hr'val
    exact WithZero.exp_ne_zero hr'val.symm
  have hr'P : r' ∈ P := by
    rw [hmem, hr'val, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  obtain ⟨c, hc⟩ := hdvd r' hr'P
  have hg0 : (g : K) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hc
    exact hr'0 hc
  refine ⟨Units.mk0 (g : K) hg0, ?_, ?_⟩
  · have hpos : 0 < principalDivisor (Units.mk0 (g : K) hg0) v :=
      (valuation_lt_one_iff_principalDivisor_pos v _).1 hgP
    have hle := principalDivisor_le_of_eq_mul S c.2 hr'0 hg0 hc hv
    have hr'ord : principalDivisor (Units.mk0 (r' : K) hr'0) v = 1 := by
      have h := valuation_eq_exp_neg_principalDivisor v (Units.mk0 (r' : K) hr'0)
      rw [Units.val_mk0, hr'val, WithZero.exp_inj] at h
      omega
    omega
  · intro w hw hwv
    -- An element of `𝓞 K` lying in the prime of `v` but not in that of `w`.
    have hnle : ¬ v.asIdeal ≤ w.asIdeal := by
      intro hle
      apply hwv
      exact (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hle)).symm
    obtain ⟨s, hsv, hsw⟩ := IsConcreteLE.not_le_iff_exists.1 hnle
    let s' : 𝓞S := ⟨algebraMap (𝓞 K) K s, (Set.integer (R := 𝓞 K)
      (S : Set (FinitePlace K)) K).algebraMap_mem s⟩
    have hs'w : w.valuation K (s' : K) = 1 :=
      (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K) w).2 hsw
    have hs'P : s' ∈ P := by
      rw [hmem]
      exact (valuation_lt_one_iff_mem v s).2 hsv
    have hs'0 : (s' : K) ≠ 0 := by
      intro h
      rw [h, map_zero] at hs'w
      exact zero_ne_one hs'w
    obtain ⟨c', hc'⟩ := hdvd s' hs'P
    have hle := principalDivisor_le_of_eq_mul S c'.2 hs'0 hg0 hc' hw
    have hs'ord : principalDivisor (Units.mk0 (s' : K) hs'0) w = 0 :=
      (valuation_eq_one_iff_principalDivisor_eq_zero w _).1 hs'w
    have hnonneg := principalDivisor_nonneg_of_mem S g.2 hg0 hw
    omega

end SIntegerPowerDecomposition

open SIntegerPowerDecomposition in
/-- **S-integer power factorization**: the arithmetic input to the rank-two example of
Kazhdan–Patterson, *Metaplectic forms*, §II.3, pp. 128–129, with the order condition at the
finite places outside `S` from p. 128 and ordinary `S`-units. -/
theorem kpSIntegerPowerDecomposition : KPSIntegerPowerDecompositionStatement.{u} := by
  intro K _ _ S n _ hS a
  classical
  constructor
  · intro hdiv
    choose π hπv hπw using fun (v : FinitePlace K) (hv : v ∉ S) =>
      exists_principalDivisor_eq_single S hS hv
    let ρ : FinitePlace K → Kˣ := fun v => if hv : v ∈ S then 1 else π v hv
    have hρ : ∀ v, ∀ w ∉ S, principalDivisor (ρ v) w = if v = w then 1 else 0 := by
      intro v w hw
      by_cases hv : v ∈ S
      · have hvw : v ≠ w := fun h => hw (h ▸ hv)
        simp [ρ, hv, hvw]
      · by_cases hvw : v = w
        · subst hvw
          simp [ρ, hv, hπv]
        · simp [ρ, hv, hvw, hπw v hv w hw (Ne.symm hvw)]
    let b : Kˣ := ∏ v ∈ (principalDivisor a).support, ρ v ^ (principalDivisor a v / n)
    have hb : ∀ w ∉ S, principalDivisor b w = principalDivisor a w / n := by
      intro w hw
      simp only [b, principalDivisor_prod, principalDivisor_zpow, Finsupp.coe_finsetSum,
        Finset.sum_apply, Finsupp.smul_apply, hρ _ w hw, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff]
      split_ifs with h
      · rfl
      · rw [not_not.1 h, Int.zero_ediv]
    refine ⟨b, ⟨a * (b ^ n)⁻¹, ?_⟩, by simp⟩
    rw [mem_sUnits_iff]
    intro w hw
    rw [principalDivisor_mul, Langlands.Global.HeckeDivisor.principalDivisor_inv, principalDivisor_pow, Finsupp.add_apply,
      Finsupp.neg_apply, Finsupp.smul_apply, hb w hw, nsmul_eq_mul]
    rw [Int.mul_ediv_cancel' (hdiv w hw)]
    ring
  · rintro ⟨b, e, rfl⟩ v hv
    rw [principalDivisor_mul, principalDivisor_pow, Finsupp.add_apply, Finsupp.smul_apply,
      (mem_sUnits_iff S (e : Kˣ)).1 e.2 v hv, add_zero, nsmul_eq_mul]
    exact Dvd.intro _ rfl

end Langlands.KazhdanPatterson
