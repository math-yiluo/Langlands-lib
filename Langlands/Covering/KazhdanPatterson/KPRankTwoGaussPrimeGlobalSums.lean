import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussPrimeLocalSums
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussPrimeResidueSymbol

/-! # Restricted Gauss sums with modulus `π ^ k * c₀` -/

noncomputable section

set_option autoImplicit false

open Filter Topology IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.Global Langlands.Global.CompletionPadic Langlands.Global.HeckeDivisor
open Langlands.Global.HeckeFunctionalEquation
open Langlands.KTheory Langlands.ClassFieldTheory.Local ValuativeRel
open Langlands.GaloisCohomology (unitsPow mem_unitsPow)
open GlobalClassFieldTheory.Reciprocity
open scoped NumberField nonZeroDivisors RestrictedProduct

universe u

namespace Langlands.KazhdanPatterson.KPRankTwoGaussPrime

open KPRankTwoGaussFactor

variable {K : Type u} [Field K] [NumberField K]

local notation "R[" S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

section Products

theorem valuation_eq_exp_principalDivisor_unit (a : Kˣ) (w : FinitePlace K) :
    w.valuation K (a : K) = WithZero.exp (-principalDivisor a w) := by
  rw [Hecke.valuation_eq_exp_neg_count w a.ne_zero, principalDivisor_apply]

theorem valuation_eq_exp_toNat {a : Kˣ} {w : FinitePlace K} (h : w.valuation K (a : K) ≤ 1) :
    w.valuation K (a : K) = WithZero.exp (-((principalDivisor a w).toNat : ℤ)) := by
  rw [valuation_eq_exp_principalDivisor_unit] at h ⊢
  rw [← WithZero.exp_zero, WithZero.exp_le_exp] at h
  rw [Int.toNat_of_nonneg (by omega)]

theorem one_le_toNat_of_lt_one {a : Kˣ} {w : FinitePlace K} (h : w.valuation K (a : K) < 1) :
    1 ≤ (principalDivisor a w).toNat := by
  rw [valuation_eq_exp_principalDivisor_unit, WithZero.exp_lt_one_iff] at h
  omega

theorem toNat_principalDivisor_eq {a : Kˣ} {w : FinitePlace K} {e : ℕ}
    (h : w.valuation K (a : K) = WithZero.exp (-(e : ℤ))) : (principalDivisor a w).toNat = e := by
  rw [valuation_eq_exp_principalDivisor_unit] at h
  have h' := WithZero.exp_injective h
  rw [neg_inj] at h'
  rw [h', Int.toNat_natCast]

theorem isKPRankTwoGaussAdditiveCharacter_mono {ψ : AddChar (Adeles K) Circle}
    {S S' : Finset (FinitePlace K)} (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (hSS : S ⊆ S') : IsKPRankTwoGaussAdditiveCharacter ψ S' :=
  ⟨hψ.1, hψ.2.1, hψ.2.2.1, fun w hw => hψ.2.2.2 w fun h => hw (hSS h)⟩

variable {n : ℕ} [NeZero n] (hζ : (primitiveRoots n K).Nonempty)

/-- The local Gauss sum at a finite place outside `S` for a modulus `c ∈ Kˣ`, extended by `1`
on `S`. -/
def gaussLocalK (S : Finset (FinitePlace K)) (ε : rootsOfUnity n K →* ℂˣ)
    (ψ : AddChar (Adeles K) Circle) (X : K) (c : Kˣ) (w : FinitePlace K) : ℂ := by
  classical
  exact if hw : w ∈ S then 1 else
    unitSum S w hw (principalDivisor c w).toNat (localTermFun hζ ε ψ X c w)

theorem gaussLocalK_of_not_mem {S : Finset (FinitePlace K)} (ε : rootsOfUnity n K →* ℂˣ)
    (ψ : AddChar (Adeles K) Circle) (X : K) (c : Kˣ) {w : FinitePlace K} (hw : w ∉ S) :
    gaussLocalK hζ S ε ψ X c w =
      unitSum S w hw (principalDivisor c w).toNat (localTermFun hζ ε ψ X c w) := by
  classical
  simp only [gaussLocalK, dite_eq_right hw]

/-- The product of the local Gauss sums over the divisor of `c` outside `S`. -/
def gaussProd (S : Finset (FinitePlace K)) (ε : rootsOfUnity n K →* ℂˣ)
    (ψ : AddChar (Adeles K) Circle) (X : K) (c : Kˣ) : ℂ :=
  ∏ w ∈ divisorPlaces S c, gaussLocalK hζ S ε ψ X c w

theorem kpRestrictedGaussSum_eq_gaussProd {S : Finset (FinitePlace K)}
    (htame : ∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (ε : rootsOfUnity n K →* ℂˣ) {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (X c : R[S]) (hc : c ≠ 0) (T : Finset R[S])
    (hT : IsKPRestrictedGaussRepresentativeSet ψ S (X : K) c T) :
    kpRestrictedGaussSum hζ ε ψ S (X : K) c hc T = gaussProd hζ S ε ψ (X : K) (unitOf c hc) :=
  kpRestrictedGaussSum_eq_prod_gaussLocal hζ htame ε hψ X c hc T hT

/-- The local Gauss sum at a place outside `insert v S` is the same over the `S`-integers and
over the `insert v S`-integers. -/
theorem gaussLocalK_insert [DecidableEq (FinitePlace K)] {S : Finset (FinitePlace K)}
    {v w : FinitePlace K} (hwS' : w ∉ insert v S) (ε : rootsOfUnity n K →* ℂˣ) {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (htame : Sum.inl w ∈ kpNumberFieldTamePlaces (K := K) n) (X : K) (c : Kˣ)
    (hX : w.valuation K X ≤ 1) (hc : w.valuation K (c : K) < 1) :
    gaussLocalK hζ S ε ψ X c w = gaussLocalK hζ (insert v S) ε ψ X c w := by
  have hwS : w ∉ S := fun h => hwS' (Finset.mem_insert_of_mem h)
  have he1 := one_le_toNat_of_lt_one hc
  have hce := valuation_eq_exp_toNat hc.le
  rw [gaussLocalK_of_not_mem hζ ε ψ X c hwS, gaussLocalK_of_not_mem hζ ε ψ X c hwS']
  exact unitSum_eq_of_subset (Finset.subset_insert v S) hwS' he1
    (localTermFun_isLocallyConstantAt hζ ε hψ X c hwS htame he1
      (by rw [hce]; exact mul_le_of_le_one_left' hX))

theorem ε_localPairing_pow_of_dvd (ε : rootsOfUnity n K →* ℂˣ) (w : FinitePlace K) (a b : Kˣ)
    {k : ℕ} (hk : n ∣ k) : ((ε (localPairing hζ w a b) : ℂˣ) : ℂ) ^ k = 1 := by
  obtain ⟨j, rfl⟩ := hk
  rw [pow_mul, ← Units.val_pow_eq_pow_val, ← map_pow, localPairing_pow_n, map_one,
    Units.val_one, one_pow]

end Products

section Prime

variable {n : ℕ} [NeZero n] (hζ : (primitiveRoots n K).Nonempty)
variable [DecidableEq (FinitePlace K)] {S : Finset (FinitePlace K)} {v : FinitePlace K} {π : Kˣ}

theorem valuation_prime_self (hvS : v ∉ S)
    (hπ : ∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0) :
    v.valuation K (π : K) = WithZero.exp (-1) := by
  rw [valuation_eq_exp_principalDivisor_unit, hπ v hvS, ite_eq_left rfl]

theorem valuation_prime_of_ne (hπ : ∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0)
    {w : FinitePlace K} (hwS : w ∉ S) (hwv : w ≠ v) : w.valuation K (π : K) = 1 := by
  rw [valuation_eq_exp_principalDivisor_unit, hπ w hwS, ite_eq_right hwv, neg_zero, WithZero.exp_zero]

theorem valuation_pow_mul_of_ne (hπ : ∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0)
    {w : FinitePlace K} (hwS : w ∉ S) (hwv : w ≠ v) (c₀ : Kˣ) (k : ℕ) :
    w.valuation K ((π ^ k * c₀ : Kˣ) : K) = w.valuation K (c₀ : K) := by
  rw [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow,
    valuation_prime_of_ne hπ hwS hwv, one_pow, one_mul]

theorem mem_divisorPlaces_pow_mul (hvS : v ∉ S)
    (hπ : ∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0) {c₀ : Kˣ}
    (hc₀ : v.valuation K (c₀ : K) = 1) (k : ℕ) {w : FinitePlace K} :
    w ∈ divisorPlaces S (π ^ k * c₀) ↔ (w = v ∧ 1 ≤ k) ∨ w ∈ divisorPlaces (insert v S) c₀ := by
  by_cases hwv : w = v
  · subst hwv
    have hD : w ∉ divisorPlaces (insert w S) c₀ :=
      fun h => (mem_divisorPlaces.mp h).1 (Finset.mem_insert_self w S)
    rw [mem_divisorPlaces, valuation_pow_mul (valuation_prime_self hvS hπ) hc₀ k,
      WithZero.exp_lt_one_iff]
    constructor
    · rintro ⟨-, h⟩
      exact Or.inl ⟨rfl, by omega⟩
    · rintro (⟨-, h⟩ | h)
      · exact ⟨hvS, by omega⟩
      · exact absurd h hD
  · rw [mem_divisorPlaces, mem_divisorPlaces, Finset.mem_insert]
    by_cases hwS : w ∈ S
    · simp only [hwS, not_true_eq_false, false_and, or_true, hwv, or_false]
    · rw [valuation_pow_mul_of_ne hπ hwS hwv]
      simp only [hwS, hwv, not_false_eq_true, true_and, false_and, false_or, or_false]

theorem prod_divisorPlaces_pow_mul (hvS : v ∉ S)
    (hπ : ∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0) {c₀ : Kˣ}
    (hc₀ : v.valuation K (c₀ : K) = 1) (k : ℕ) (f : FinitePlace K → ℂ) :
    ∏ w ∈ divisorPlaces S (π ^ k * c₀), f w =
      (if k = 0 then 1 else f v) * ∏ w ∈ divisorPlaces (insert v S) c₀, f w := by
  have hD : v ∉ divisorPlaces (insert v S) c₀ :=
    fun h => (mem_divisorPlaces.mp h).1 (Finset.mem_insert_self v S)
  by_cases hk : k = 0
  · have h : divisorPlaces S (π ^ k * c₀) = divisorPlaces (insert v S) c₀ := by
      ext w
      rw [mem_divisorPlaces_pow_mul hvS hπ hc₀ k]
      constructor
      · rintro (⟨-, h⟩ | h)
        · omega
        · exact h
      · exact Or.inr
    rw [h, ite_eq_left hk, one_mul]
  · have h : divisorPlaces S (π ^ k * c₀) = insert v (divisorPlaces (insert v S) c₀) := by
      ext w
      rw [mem_divisorPlaces_pow_mul hvS hπ hc₀ k, Finset.mem_insert]
      constructor
      · rintro (⟨h, -⟩ | h)
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl ⟨h, by omega⟩
        · exact Or.inr h
    rw [h, Finset.prod_insert hD, ite_eq_right hk]

/-- At a place of the divisor of `c₀` outside `insert v S`, the factor `π ^ k` of the modulus
contributes the symbol `ε((c₀, π)_w) ^ k`. -/
theorem gaussLocalK_pow_mul_of_mem (_hvS : v ∉ S)
    (hπ : ∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0)
    (htame : ∀ w ∉ S, Sum.inl w ∈ kpNumberFieldTamePlaces (K := K) n)
    (ε : rootsOfUnity n K →* ℂˣ) {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) {X : K}
    (hX : ∀ w ∉ S, w.valuation K X ≤ 1) {c₀ : Kˣ} {w : FinitePlace K}
    (hw : w ∈ divisorPlaces (insert v S) c₀) (k : ℕ) :
    gaussLocalK hζ S ε ψ X (π ^ k * c₀) w =
      ((ε (localPairing hζ w c₀ π) : ℂˣ) : ℂ) ^ k * gaussLocalK hζ (insert v S) ε ψ X c₀ w := by
  obtain ⟨hwS', hw1⟩ := mem_divisorPlaces.mp hw
  have hwS : w ∉ S := fun h => hwS' (Finset.mem_insert_of_mem h)
  have hwv : w ≠ v := fun h => hwS' (h ▸ Finset.mem_insert_self v S)
  have he1 := one_le_toNat_of_lt_one hw1
  have hce := valuation_eq_exp_toNat hw1.le
  have hord : (principalDivisor (π ^ k * c₀) w).toNat = (principalDivisor c₀ w).toNat :=
    toNat_principalDivisor_eq ((valuation_pow_mul_of_ne hπ hwS hwv c₀ k).trans hce)
  rw [gaussLocalK_of_not_mem hζ ε ψ X _ hwS, gaussLocalK_of_not_mem hζ ε ψ X _ hwS', hord,
    unitSum_cofactor hζ ε hψ X π c₀ hwS (htame w hwS) (valuation_prime_of_ne hπ hwS hwv) he1 hce
      (hX w hwS) k]
  congr 1
  exact unitSum_eq_of_subset (Finset.subset_insert v S) hwS' he1
    (localTermFun_isLocallyConstantAt hζ ε hψ X c₀ hwS (htame w hwS) he1
      (by rw [hce]; exact mul_le_of_le_one_left' (hX w hwS)))

/-- Shifting `X` by a power of `π` at a place of the divisor of `c₀` outside `insert v S`. -/
theorem gaussLocalK_shift (_hvS : v ∉ S)
    (hπ : ∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0)
    (htame : ∀ w ∉ S, Sum.inl w ∈ kpNumberFieldTamePlaces (K := K) n)
    (ε : rootsOfUnity n K →* ℂˣ) {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) {X : K}
    (hX : ∀ w ∉ S, w.valuation K X ≤ 1) {c₀ : Kˣ} {w : FinitePlace K}
    (hw : w ∈ divisorPlaces (insert v S) c₀) (m : ℤ) :
    gaussLocalK hζ (insert v S) ε ψ X c₀ w =
      ((ε (localPairing hζ w c₀ π) : ℂˣ) : ℂ) ^ m *
        gaussLocalK hζ (insert v S) ε ψ (X * (π : K) ^ m) c₀ w := by
  obtain ⟨hwS', hw1⟩ := mem_divisorPlaces.mp hw
  have hwS : w ∉ S := fun h => hwS' (Finset.mem_insert_of_mem h)
  have hwv : w ≠ v := fun h => hwS' (h ▸ Finset.mem_insert_self v S)
  have he1 := one_le_toNat_of_lt_one hw1
  have hce := valuation_eq_exp_toNat hw1.le
  rw [gaussLocalK_of_not_mem hζ ε ψ _ _ hwS', gaussLocalK_of_not_mem hζ ε ψ _ _ hwS']
  exact unitSum_cofactor_shift hζ ε (isKPRankTwoGaussAdditiveCharacter_mono hψ
    (Finset.subset_insert v S)) X π c₀ hwS' (htame w hwS) (valuation_prime_of_ne hπ hwS hwv)
    he1 hce (hX w hwS) m

/-- **Case `n ∣ k ≤ ℓ`.** -/
theorem gaussProd_pow_mul_of_dvd (hvS : v ∉ S)
    (hπ : ∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0)
    (htame : ∀ w ∉ S, Sum.inl w ∈ kpNumberFieldTamePlaces (K := K) n)
    (ε : rootsOfUnity n K →* ℂˣ) {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) {X : K}
    (hX : ∀ w ∉ S, w.valuation K X ≤ 1) {ℓ : ℕ}
    (hXv : v.valuation K X = WithZero.exp (-(ℓ : ℤ))) {c₀ : Kˣ}
    (hc₀ : v.valuation K (c₀ : K) = 1) {k : ℕ} (hkℓ : k ≤ ℓ) (hnk : n ∣ k) :
    gaussProd hζ S ε ψ X (π ^ k * c₀) =
      (if k = 0 then 1 else
        ((Ideal.absNorm v.asIdeal ^ k - Ideal.absNorm v.asIdeal ^ (k - 1) : ℕ) : ℂ)) *
        gaussProd hζ (insert v S) ε ψ X c₀ := by
  unfold gaussProd
  rw [prod_divisorPlaces_pow_mul hvS hπ hc₀ k]
  congr 1
  · by_cases hk : k = 0
    · rw [ite_eq_left hk, ite_eq_left hk]
    · rw [ite_eq_right hk, ite_eq_right hk, gaussLocalK_of_not_mem hζ ε ψ X _ hvS,
        toNat_principalDivisor_eq (valuation_pow_mul (valuation_prime_self hvS hπ) hc₀ k)]
      exact unitSum_prime_of_dvd hζ ε hψ hvS (htame v hvS) X π c₀ (valuation_prime_self hvS hπ)
        hc₀ hXv (by omega) hkℓ hnk
  · refine Finset.prod_congr rfl fun w hw => ?_
    rw [gaussLocalK_pow_mul_of_mem hζ hvS hπ htame ε hψ hX hw k,
      ε_localPairing_pow_of_dvd hζ ε w c₀ π hnk, one_mul]

/-- **Vanishing cases**: `k ≤ ℓ` with `n ∤ k`, and `k ≥ ℓ + 2`. -/
theorem gaussProd_pow_mul_eq_zero (hvS : v ∉ S)
    (hπ : ∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0) (hπS : (π : K) ∈ R[S])
    (htame : ∀ w ∉ S, Sum.inl w ∈ kpNumberFieldTamePlaces (K := K) n)
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε) {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (X : K) {ℓ : ℕ}
    (hXv : v.valuation K X = WithZero.exp (-(ℓ : ℤ))) {c₀ : Kˣ}
    (hc₀ : v.valuation K (c₀ : K) = 1) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : (k ≤ ℓ ∧ ¬ n ∣ k) ∨ ℓ + 2 ≤ k) :
    gaussProd hζ S ε ψ X (π ^ k * c₀) = 0 := by
  have hπv := valuation_prime_self hvS hπ
  unfold gaussProd
  rw [prod_divisorPlaces_pow_mul hvS hπ hc₀ k, ite_eq_right (by omega),
    gaussLocalK_of_not_mem hζ ε ψ X _ hvS, toNat_principalDivisor_eq (valuation_pow_mul hπv hc₀ k)]
  convert zero_mul _
  rcases hk with ⟨hkℓ, hnk⟩ | hk
  · obtain ⟨a, ha, hord⟩ := exists_localPairing_pow_eq_one_imp_dvd hζ v (htame v hvS) π hπv
    exact unitSum_prime_eq_zero_of_witness hζ ε hψ hvS (htame v hvS) X π c₀ hπv hc₀ hXv hk1 hkℓ
      ha fun h => hnk (hord k ((map_eq_one_iff ε hε).mp h))
  · exact unitSum_prime_eq_zero_of_large hζ ε hψ hvS (htame v hvS) X π c₀ hπS hπv hc₀ hXv hk

/-- **Hilbert reciprocity** for `c₀` and `π`: the symbols at `v` and at the divisor of `c₀`
outside `insert v S` multiply to one when `c₀` is an `n`-th power at `S` and at infinity. -/
theorem localPairing_reciprocity (_hvS : v ∉ S)
    (hπ : ∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0)
    (htame : ∀ w ∉ S, Sum.inl w ∈ kpNumberFieldTamePlaces (K := K) n) {c₀ : Kˣ}
    (hpow : c₀ ∈ kpGaussLocallyNthPowers S n)
    (hc₀ : ∀ w ∉ insert v S, w.valuation K (c₀ : K) ≤ 1) :
    localPairing hζ v c₀ π * ∏ w ∈ divisorPlaces (insert v S) c₀, localPairing hζ w c₀ π = 1 := by
  classical
  let P := WeilHilbertSymbol.kpNumberFieldPlacePairing hζ
  let f (u : NumberFieldPlace K) := P u (mapPlaceUnit u c₀) (mapPlaceUnit u π)
  let D := divisorPlaces (insert v S) c₀
  have hD : v ∉ D := fun h => (mem_divisorPlaces.mp h).1 (Finset.mem_insert_self v S)
  let J := (insert v D).image (Sum.inl : FinitePlace K → NumberFieldPlace K)
  have hp (u : NumberFieldPlace K) (hu : Sum.elim (· ∈ S) (fun _ => True) u) : f u = 1 := by
    obtain ⟨b, hb⟩ := mapPlaceUnit_isNthPower hpow u hu
    change P u (mapPlaceUnit u c₀) (mapPlaceUnit u π) = 1
    rw [← hb, placePairing_pow_left]
  have hJ : Function.mulSupport f ⊆ (J : Set (NumberFieldPlace K)) := by
    intro u hu
    by_contra huJ
    apply hu
    rcases u with w | w
    · by_cases hwS : w ∈ S
      · exact hp (.inl w) hwS
      · have hwvD : w ∉ insert v D := fun h => huJ (Finset.mem_image_of_mem Sum.inl h)
        have hwv : w ≠ v := fun h => hwvD (h ▸ Finset.mem_insert_self v D)
        have hwD : w ∉ D := fun h => hwvD (Finset.mem_insert_of_mem h)
        have hwS' : w ∉ insert v S := by
          rw [Finset.mem_insert]
          rintro (h | h)
          · exact hwv h
          · exact hwS h
        have hcw : w.valuation K (c₀ : K) = 1 :=
          (hc₀ w hwS').antisymm (le_of_not_gt fun h => hwD (mem_divisorPlaces.mpr ⟨hwS', h⟩))
        exact localPairing_of_valuation_eq_one hζ w (htame w hwS) hcw
          (valuation_prime_of_ne hπ hwS hwv)
    · exact hp (.inr w) trivial
  have hprod : ∏ u ∈ J, f u = 1 :=
    (finprod_eq_prod_of_mulSupport_subset f hJ).symm.trans
      (WeilHilbertSymbol.kpNumberFieldPlacePairing_product hζ c₀ π)
  rw [Finset.prod_image Sum.inl_injective.injOn, Finset.prod_insert hD] at hprod
  exact hprod

/-- **Case `k = ℓ + 1`.** -/
theorem gaussProd_pow_mul_critical (hvS : v ∉ S)
    (hπ : ∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0)
    (htame : ∀ w ∉ S, Sum.inl w ∈ kpNumberFieldTamePlaces (K := K) n)
    (ε : rootsOfUnity n K →* ℂˣ) {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) {X : K}
    (hX : ∀ w ∉ S, w.valuation K X ≤ 1) {ℓ : ℕ}
    (hXv : v.valuation K X = WithZero.exp (-(ℓ : ℤ))) {c₀ : Kˣ}
    (hc₀ : v.valuation K (c₀ : K) = 1) (hpow : c₀ ∈ kpGaussLocallyNthPowers S n)
    (hc₀S : ∀ w ∉ insert v S, w.valuation K (c₀ : K) ≤ 1) :
    gaussProd hζ S ε ψ X (π ^ (ℓ + 1) * c₀) =
      ((Ideal.absNorm v.asIdeal ^ ℓ : ℕ) : ℂ) *
        gaussLocalK hζ S (ε ^ (ℓ + 1)) ψ (X / (π : K) ^ ℓ) π v *
        gaussProd hζ (insert v S) ε ψ (X * (π : K) ^ ((n : ℤ) - 2 * (ℓ + 1))) c₀ := by
  have hπv := valuation_prime_self hvS hπ
  set D := divisorPlaces (insert v S) c₀ with hDdef
  set m : ℤ := (n : ℤ) - 2 * (ℓ + 1) with hmdef
  let η (w : FinitePlace K) : ℂˣ := ε (localPairing hζ w c₀ π)
  have hηn (w : FinitePlace K) : η w ^ n = 1 := by
    change ε (localPairing hζ w c₀ π) ^ n = 1
    rw [← map_pow, localPairing_pow_n, map_one]
  -- the symbol at `v`
  have hrec : ε (localPairing hζ v π c₀) = ∏ w ∈ D, η w := by
    have h := localPairing_reciprocity hζ hvS hπ htame hpow hc₀S
    rw [localPairing_swap hζ v c₀ π, inv_eq_of_mul_eq_one_right h, map_prod]
  -- the local factors outside `v`
  have hw (w : FinitePlace K) (hw : w ∈ D) :
      gaussLocalK hζ S ε ψ X (π ^ (ℓ + 1) * c₀) w =
        ((η w)⁻¹ ^ (ℓ + 1) : ℂˣ) * gaussLocalK hζ (insert v S) ε ψ (X * (π : K) ^ m) c₀ w := by
    rw [gaussLocalK_pow_mul_of_mem hζ hvS hπ htame ε hψ hX hw,
      gaussLocalK_shift hζ hvS hπ htame ε hψ hX hw m, ← mul_assoc]
    congr 1
    change ((η w : ℂˣ) : ℂ) ^ (ℓ + 1) * ((η w : ℂˣ) : ℂ) ^ m = _
    rw [← Units.val_pow_eq_pow_val, ← Units.val_zpow_eq_zpow_val, ← Units.val_mul]
    congr 1
    rw [← zpow_natCast, ← zpow_add,
      show ((ℓ + 1 : ℕ) : ℤ) + m = (n : ℤ) + (-((ℓ + 1 : ℕ) : ℤ)) by rw [hmdef]; push_cast; ring,
      zpow_add, zpow_natCast, hηn, one_mul, zpow_neg, zpow_natCast, inv_pow]
  -- the factor at `v`
  have hvfac : gaussLocalK hζ S ε ψ X (π ^ (ℓ + 1) * c₀) v =
      ((Ideal.absNorm v.asIdeal ^ ℓ : ℕ) : ℂ) *
        (((ε (localPairing hζ v π c₀) : ℂˣ) : ℂ) ^ (ℓ + 1) *
          gaussLocalK hζ S (ε ^ (ℓ + 1)) ψ (X / (π : K) ^ ℓ) π v) := by
    rw [gaussLocalK_of_not_mem hζ ε ψ X _ hvS,
      toNat_principalDivisor_eq (valuation_pow_mul hπv hc₀ (ℓ + 1)),
      gaussLocalK_of_not_mem hζ _ ψ _ _ hvS,
      toNat_principalDivisor_eq (e := 1) (by rw [hπv]; rfl)]
    exact unitSum_prime_critical hζ ε hψ hvS (htame v hvS) X π c₀ hπv hc₀ hXv
  unfold gaussProd
  rw [prod_divisorPlaces_pow_mul hvS hπ hc₀ (ℓ + 1), ite_eq_right (by omega), hvfac,
    Finset.prod_congr rfl hw, Finset.prod_mul_distrib, ← Units.coe_prod, Finset.prod_pow,
    Finset.prod_inv_distrib, ← hrec]
  have hAB : ((ε (localPairing hζ v π c₀) : ℂˣ) : ℂ) ^ (ℓ + 1) *
      (((ε (localPairing hζ v π c₀))⁻¹ ^ (ℓ + 1) : ℂˣ) : ℂ) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow,
      Units.val_one]
  linear_combination
    ((Ideal.absNorm v.asIdeal ^ ℓ : ℕ) : ℂ) *
      gaussLocalK hζ S (ε ^ (ℓ + 1)) ψ (X / (π : K) ^ ℓ) π v *
      (∏ w ∈ D, gaussLocalK hζ (insert v S) ε ψ (X * (π : K) ^ m) c₀ w) * hAB

end Prime

end Langlands.KazhdanPatterson.KPRankTwoGaussPrime
