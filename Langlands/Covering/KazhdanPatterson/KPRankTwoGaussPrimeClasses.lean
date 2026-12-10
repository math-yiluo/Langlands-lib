import Langlands.Global.HeckeCharacterUnramifiedNorm
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussPrimeGlobalSums
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussDirichletSummability
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussSumWellDefinedProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussHeckeExtension

/-! # Modulus classes before and after adjoining a place -/

noncomputable section

set_option autoImplicit false

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.Global Langlands.Global.HeckeDivisor
open Langlands.GaloisCohomology (unitsPow mem_unitsPow unitsPowIn mem_unitsPowIn)
open scoped NumberField

universe u

namespace Langlands.KazhdanPatterson.KPRankTwoGaussPrime

open KPRankTwoGaussFactor

variable {K : Type u} [Field K] [NumberField K]

local notation "R[" S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

section Divisors

theorem principalDivisor_pow_apply (a : Kˣ) (k : ℕ) (w : FinitePlace K) :
    principalDivisor (a ^ k) w = k * principalDivisor a w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, principalDivisor_mul, Finsupp.add_apply, ih]
    push_cast
    ring

theorem principalDivisor_zpow_apply (a : Kˣ) (z : ℤ) (w : FinitePlace K) :
    principalDivisor (a ^ z) w = z * principalDivisor a w := by
  cases z with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, principalDivisor_pow_apply]
  | negSucc k =>
    rw [zpow_negSucc, principalDivisor_inv, Finsupp.neg_apply, principalDivisor_pow_apply,
      Int.negSucc_eq]
    push_cast
    ring

theorem principalDivisor_inv_apply (a : Kˣ) (w : FinitePlace K) :
    principalDivisor a⁻¹ w = -principalDivisor a w := by
  rw [principalDivisor_inv, Finsupp.neg_apply]

theorem principalDivisor_mul_apply (a b : Kˣ) (w : FinitePlace K) :
    principalDivisor (a * b) w = principalDivisor a w + principalDivisor b w := by
  rw [principalDivisor_mul, Finsupp.add_apply]

theorem valuation_eq_one_iff_principalDivisor {a : Kˣ} {w : FinitePlace K} :
    w.valuation K (a : K) = 1 ↔ principalDivisor a w = 0 := by
  rw [valuation_eq_exp_principalDivisor_unit, ← WithZero.exp_zero]
  constructor
  · intro h
    have := WithZero.exp_injective h
    omega
  · intro h
    rw [h, neg_zero]

variable {S : Finset (FinitePlace K)}

theorem mem_integer_iff_principalDivisor {a : Kˣ} :
    (a : K) ∈ R[S] ↔ ∀ w ∉ S, 0 ≤ principalDivisor a w := by
  show (∀ w ∉ S, w.valuation K (a : K) ≤ 1) ↔ _
  refine forall₂_congr fun w _ => ?_
  rw [valuation_eq_exp_principalDivisor_unit, ← WithZero.exp_zero, WithZero.exp_le_exp,
    neg_nonpos]

theorem valuation_sUnit (u : (R[S])ˣ) {w : FinitePlace K} (hw : w ∉ S) :
    w.valuation K ((u : R[S]) : K) = 1 := by
  have h1 : w.valuation K ((u : R[S]) : K) ≤ 1 := (u : R[S]).2 w hw
  have h2 : w.valuation K (((u⁻¹ : (R[S])ˣ) : R[S]) : K) ≤ 1 := ((u⁻¹ : (R[S])ˣ) : R[S]).2 w hw
  have h3 : w.valuation K ((u : R[S]) : K) * w.valuation K (((u⁻¹ : (R[S])ˣ) : R[S]) : K) = 1 := by
    rw [← map_mul, ← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one, map_one]
  refine le_antisymm h1 ?_
  calc (1 : _) = _ := h3.symm
    _ ≤ w.valuation K ((u : R[S]) : K) := mul_le_of_le_one_right' h2

theorem principalDivisor_sUnit (u : (R[S])ˣ) {w : FinitePlace K} (hw : w ∉ S) :
    principalDivisor (Units.map (algebraMap R[S] K).toMonoidHom u) w = 0 :=
  valuation_eq_one_iff_principalDivisor.mp (valuation_sUnit u hw)

end Divisors

section Classes

variable {S : Finset (FinitePlace K)} {n : ℕ}

theorem exists_sUnit_of_mk_eq {c c' : KPGaussModulus K S n}
    (h : Quotient.mk (kpGaussModulusSetoid K S n) c = Quotient.mk _ c') :
    ∃ u ∈ kpGaussModulusUnits S n,
      c'.val = c.val * Units.map (algebraMap R[S] K).toMonoidHom u := by
  have h' := Quotient.exact h
  change (QuotientGroup.mk c.val : Kˣ ⧸ (kpGaussModulusUnits S n).map
    (Units.map (algebraMap R[S] K).toMonoidHom)) = QuotientGroup.mk c'.val at h'
  rw [QuotientGroup.eq] at h'
  obtain ⟨u, hu, hue⟩ := Subgroup.mem_map.mp h'
  exact ⟨u, hu, by rw [hue, mul_inv_cancel_left]⟩

theorem principalDivisor_eq_of_mk_eq {c c' : KPGaussModulus K S n}
    (h : Quotient.mk (kpGaussModulusSetoid K S n) c = Quotient.mk _ c') {w : FinitePlace K}
    (hw : w ∉ S) : principalDivisor c.val w = principalDivisor c'.val w := by
  obtain ⟨u, -, hu⟩ := exists_sUnit_of_mk_eq h
  rw [hu, principalDivisor_mul_apply, principalDivisor_sUnit u hw, add_zero]

theorem principalDivisor_out_mk (c : KPGaussModulus K S n) {w : FinitePlace K} (hw : w ∉ S) :
    principalDivisor (Quotient.mk (kpGaussModulusSetoid K S n) c).out.val w =
      principalDivisor c.val w :=
  principalDivisor_eq_of_mk_eq (Quotient.out_eq _) hw

theorem mk_eq_of_principalDivisor_eq {c c' : KPGaussModulus K S n}
    (h : ∀ w ∉ S, principalDivisor c.val w = principalDivisor c'.val w) :
    Quotient.mk (kpGaussModulusSetoid K S n) c = Quotient.mk _ c' := by
  classical
  refine KPRankTwoGaussSummability.class_eq_of_modulusDivisor_eq (Finsupp.ext fun w => ?_)
  rw [KPRankTwoGaussSummability.modulusDivisor_apply,
    KPRankTwoGaussSummability.modulusDivisor_apply]
  split_ifs with hw
  · rfl
  · exact h w hw

theorem onDiagonal_mul (φ : KPGaussSeriesCharacter K S n) (a b : kpGaussLocallyNthPowers S n) :
    φ.onDiagonal (a * b) = φ.onDiagonal a * φ.onDiagonal b := by
  unfold KPGaussSeriesCharacter.onDiagonal
  rw [← map_mul]
  congr 1
  exact Prod.ext (funext fun w => Subtype.ext (map_mul _ _ _))
    (funext fun w => Subtype.ext (map_mul _ _ _))

theorem onDiagonal_one (φ : KPGaussSeriesCharacter K S n) : φ.onDiagonal 1 = 1 := by
  unfold KPGaussSeriesCharacter.onDiagonal
  rw [← map_one φ.localCharacter]
  congr 1

/-- The character `φ` on the field elements that are `n`-th powers at `S` and at infinity. -/
def onDiagonalHom (φ : KPGaussSeriesCharacter K S n) : kpGaussLocallyNthPowers S n →* ℂˣ where
  toFun := φ.onDiagonal
  map_one' := onDiagonal_one φ
  map_mul' := onDiagonal_mul φ

theorem onDiagonal_mul_sUnit (φ : KPGaussSeriesCharacter K S n) {c : Kˣ}
    (hc : c ∈ kpGaussLocallyNthPowers S n) {u : (R[S])ˣ} (hu : u ∈ kpGaussModulusUnits S n)
    (h : c * Units.map (algebraMap R[S] K).toMonoidHom u ∈ kpGaussLocallyNthPowers S n) :
    φ.onDiagonal ⟨c * Units.map (algebraMap R[S] K).toMonoidHom u, h⟩ = φ.onDiagonal ⟨c, hc⟩ := by
  have hsplit : (⟨c * Units.map (algebraMap R[S] K).toMonoidHom u, h⟩ :
      kpGaussLocallyNthPowers S n) = ⟨c, hc⟩ * ⟨_, hu⟩ := rfl
  rw [hsplit, onDiagonal_mul]
  have h1 : φ.onDiagonal ⟨_, hu⟩ = 1 := φ.trivial_on_units ⟨u, hu⟩
  rw [h1, mul_one]

variable [NeZero n] (hζ : (primitiveRoots n K).Nonempty)

theorem gaussProd_mul_sUnit [NumberField.IsTotallyComplex K]
    (htame : ∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (ε : rootsOfUnity n K →* ℂˣ) {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (X : R[S]) {c : Kˣ} (hc : (c : K) ∈ R[S])
    {u : (R[S])ˣ} (hu : u ∈ kpGaussModulusUnits S n) :
    gaussProd hζ S ε ψ (X : K) (c * Units.map (algebraMap R[S] K).toMonoidHom u) =
      gaussProd hζ S ε ψ (X : K) c := by
  set c' : R[S] := ⟨c, hc⟩
  have hc' : c' ≠ 0 := fun h => c.ne_zero (congrArg (fun x : R[S] => (x : K)) h)
  have hwd := kpRankTwoGaussSumWellDefined K n hζ S htame ε ψ hψ X
  obtain ⟨T, hT⟩ := (hwd c' hc').1
  obtain ⟨T', hT'⟩ := (hwd (c' * (u : R[S])) (mul_ne_zero hc' u.ne_zero)).1
  have h := (hwd c' hc').2 ⟨u, hu⟩ T T' hT hT'
  rw [kpRestrictedGaussSum_eq_gaussProd hζ htame ε hψ X _ _ T hT,
    kpRestrictedGaussSum_eq_gaussProd hζ htame ε hψ X _ _ T' hT'] at h
  convert h.symm using 2 <;> exact Units.ext rfl

theorem kpGaussDirichletTerm_eq_of_mk_eq [NumberField.IsTotallyComplex K]
    (htame : ∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (ε : rootsOfUnity n K →* ℂˣ) {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (X : R[S]) (φ : KPGaussSeriesCharacter K S n)
    (T : KPGaussRepresentativeFamily ψ S n X) {C : KPGaussModulusClass K S n}
    {c : KPGaussModulus K S n} (hc : Quotient.mk _ c = C) :
    kpGaussDirichletTerm hζ ε ψ X φ T C =
      gaussProd hζ S ε ψ (X : K) c.val * (φ.onDiagonal ⟨c.val, c.2.2⟩ : ℂ) := by
  unfold kpGaussDirichletTerm
  rw [kpRestrictedGaussSum_eq_gaussProd hζ htame ε hψ X _ _ _ (T C).2,
    KPRankTwoGaussSummability.unitOf_toSInteger]
  obtain ⟨u, hu, hcu⟩ := exists_sUnit_of_mk_eq ((Quotient.out_eq C).trans hc.symm)
  have h1 : gaussProd hζ S ε ψ (X : K) c.val = gaussProd hζ S ε ψ (X : K) C.out.val := by
    rw [hcu]
    exact gaussProd_mul_sUnit hζ htame ε hψ X C.out.2.1 hu
  have h2 : φ.onDiagonal ⟨c.val, c.2.2⟩ = φ.onDiagonal ⟨C.out.val, C.out.2.2⟩ := by
    have hsplit : (⟨c.val, c.2.2⟩ : kpGaussLocallyNthPowers S n) =
        ⟨C.out.val, C.out.2.2⟩ * ⟨_, hu⟩ := Subtype.ext hcu
    rw [hsplit, onDiagonal_mul]
    have h3 : φ.onDiagonal ⟨_, hu⟩ = 1 := φ.trivial_on_units ⟨u, hu⟩
    rw [h3, mul_one]
  rw [h1, h2]

end Classes

section Insert

variable {n : ℕ} [DecidableEq (FinitePlace K)] {S : Finset (FinitePlace K)} {v : FinitePlace K}

theorem kpGaussLocallyNthPowers_insert_le :
    kpGaussLocallyNthPowers (insert v S) n ≤ kpGaussLocallyNthPowers S n := by
  intro a ha
  simp only [kpGaussLocallyNthPowers, Subgroup.mem_inf, Subgroup.mem_iInf] at ha ⊢
  exact ⟨fun w => ha.1 ⟨w.1, Finset.mem_insert_of_mem w.2⟩, ha.2⟩

theorem mem_unitsPowIn_of_mem_insert {a : Kˣ}
    (ha : a ∈ kpGaussLocallyNthPowers (insert v S) n) :
    a ∈ unitsPowIn K n (FiniteCompletion K v) := by
  simp only [kpGaussLocallyNthPowers, Subgroup.mem_inf, Subgroup.mem_iInf] at ha
  exact ha.1 ⟨v, Finset.mem_insert_self v S⟩

theorem mem_kpGaussLocallyNthPowers_insert {a : Kˣ} (ha : a ∈ kpGaussLocallyNthPowers S n)
    (hv : a ∈ unitsPowIn K n (FiniteCompletion K v)) :
    a ∈ kpGaussLocallyNthPowers (insert v S) n := by
  simp only [kpGaussLocallyNthPowers, Subgroup.mem_inf, Subgroup.mem_iInf] at ha ⊢
  refine ⟨fun w => ?_, ha.2⟩
  obtain ⟨w, hw⟩ := w
  rcases Finset.mem_insert.mp hw with rfl | hw
  · exact hv
  · exact ha.1 ⟨w, hw⟩

omit [DecidableEq (FinitePlace K)] in
theorem dvd_principalDivisor_of_mem_unitsPowIn {a : Kˣ} {w : FinitePlace K}
    (ha : a ∈ unitsPowIn K n (FiniteCompletion K w)) : (n : ℤ) ∣ principalDivisor a w := by
  obtain ⟨r, hr⟩ := mem_unitsPow.mp (Subgroup.mem_comap.mp ha)
  have h1 : Valued.v (r : FiniteCompletion K w) ^ n = WithZero.exp (-principalDivisor a w) := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hr]
    exact (valuedAdicCompletion_eq_valuation' w (a : K)).trans
      (valuation_eq_exp_principalDivisor_unit a w)
  have h0 : Valued.v (r : FiniteCompletion K w) ≠ 0 := (map_ne_zero _).mpr r.ne_zero
  rw [← WithZero.exp_log h0, ← WithZero.exp_nsmul] at h1
  have h2 := WithZero.exp_injective h1
  rw [nsmul_eq_mul] at h2
  exact ⟨-WithZero.log (Valued.v (r : FiniteCompletion K w)), by linarith⟩

omit [DecidableEq (FinitePlace K)] in
theorem valued_eq_one_of_pow_eq_one {w : FinitePlace K} {r : FiniteCompletion K w}
    (hn : n ≠ 0) (h : Valued.v r ^ n = 1) : Valued.v r = 1 := by
  have h0 : Valued.v r ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn] at h
    exact zero_ne_one h
  rw [← WithZero.exp_log h0, ← WithZero.exp_nsmul, ← WithZero.exp_zero] at h
  have h1 := WithZero.exp_injective h
  rw [nsmul_eq_mul, mul_eq_zero] at h1
  rw [← WithZero.exp_log h0, h1.resolve_left (by exact_mod_cast hn), WithZero.exp_zero]

variable {π : Kˣ}

omit [NumberField K] in
theorem not_mem_of_not_mem_insert {w : FinitePlace K} (hw : w ∉ insert v S) : w ∉ S :=
  fun h => hw (Finset.mem_insert_of_mem h)

omit [NumberField K] in
theorem ne_of_not_mem_insert {w : FinitePlace K} (hw : w ∉ insert v S) : w ≠ v :=
  fun h => hw (Finset.mem_insert.mpr (Or.inl h))

/-- `π` as a unit of the ring of `insert v S`-integers. -/
def primeUnit (hπ : ∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0) :
    (R[(insert v S : Finset (FinitePlace K))])ˣ where
  val := ⟨π, fun w hw => (valuation_prime_of_ne hπ (not_mem_of_not_mem_insert hw)
    (ne_of_not_mem_insert hw)).le⟩
  inv := ⟨(π⁻¹ : Kˣ), fun w hw => by
    rw [Units.val_inv_eq_inv_val, map_inv₀, valuation_prime_of_ne hπ
      (not_mem_of_not_mem_insert hw) (ne_of_not_mem_insert hw), inv_one]⟩
  val_inv := Subtype.ext (Units.mul_inv π)
  inv_val := Subtype.ext (Units.inv_mul π)

theorem map_primeUnit (hπ : ∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0) :
    Units.map (algebraMap R[(insert v S : Finset (FinitePlace K))] K).toMonoidHom (primeUnit hπ) = π :=
  Units.ext rfl

/-- The `v`-unit obtained from `c` by an `n`-th power of `π`, when `n` divides `ord_v c`. -/
def core (v : FinitePlace K) (n : ℕ) (π c : Kˣ) : Kˣ :=
  c * (π ^ (-(principalDivisor c v / (n : ℤ)))) ^ n

theorem core_eq_mul_sUnit (hπ : ∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0)
    (c : Kˣ) :
    core v n π c = c * Units.map (algebraMap R[(insert v S : Finset (FinitePlace K))] K).toMonoidHom
      ((primeUnit hπ ^ (-(principalDivisor c v / (n : ℤ)))) ^ n) := by
  rw [map_pow, map_zpow, map_primeUnit]
  rfl

theorem principalDivisor_core (hπ : ∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0)
    {c : Kˣ} (hc : (n : ℤ) ∣ principalDivisor c v) {w : FinitePlace K} (hw : w ∉ S) :
    principalDivisor (core v n π c) w = if w = v then 0 else principalDivisor c w := by
  rw [core, principalDivisor_mul_apply, principalDivisor_pow_apply, principalDivisor_zpow_apply,
    hπ w hw]
  by_cases hwv : w = v
  · subst hwv
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hm := Int.mul_ediv_cancel' hc
    linear_combination (-1 : ℤ) * hm
  · rw [ite_eq_right hwv, ite_eq_right hwv]
    ring

theorem dvd_principalDivisor_modulus (c : KPGaussModulus K (insert v S) n) :
    (n : ℤ) ∣ principalDivisor c.val v :=
  dvd_principalDivisor_of_mem_unitsPowIn (mem_unitsPowIn_of_mem_insert c.2.2)

theorem core_mem_kpGaussLocallyNthPowers
    (hπ : ∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0)
    (c : KPGaussModulus K (insert v S) n) :
    core v n π c.val ∈ kpGaussLocallyNthPowers (insert v S) n := by
  rw [core_eq_mul_sUnit hπ]
  exact mul_mem c.2.2 (KPRankTwoGaussHecke.pow_mem_kpGaussModulusUnits _)

theorem valuation_core (hvS : v ∉ S)
    (hπ : ∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0)
    (c : KPGaussModulus K (insert v S) n) : v.valuation K (core v n π c.val : K) = 1 := by
  rw [valuation_eq_one_iff_principalDivisor,
    principalDivisor_core hπ (dvd_principalDivisor_modulus c) hvS, ite_eq_left rfl]

theorem principalDivisor_shift (hπ : ∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0)
    (k : ℕ) (c : KPGaussModulus K (insert v S) n) {w : FinitePlace K} (hw : w ∉ S) :
    principalDivisor (π ^ k * core v n π c.val) w =
      if w = v then (k : ℤ) else principalDivisor c.val w := by
  rw [principalDivisor_mul_apply, principalDivisor_pow_apply, hπ w hw,
    principalDivisor_core hπ (dvd_principalDivisor_modulus c) hw]
  split_ifs <;> ring

/-- The modulus `π ^ k * core c` for `S` attached to a modulus `c` for `insert v S`. -/
def shiftMod (hπ : ∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0) {k : ℕ}
    (hk : π ^ k ∈ kpGaussLocallyNthPowers S n) (c : KPGaussModulus K (insert v S) n) :
    KPGaussModulus K S n :=
  ⟨π ^ k * core v n π c.val, mem_integer_iff_principalDivisor.mpr fun w hw => by
    rw [principalDivisor_shift hπ k c hw]
    split_ifs with hwv
    · exact Int.natCast_nonneg k
    · exact KPRankTwoGaussSummability.principalDivisor_nonneg_of_mem c.2.1
        (fun h => (Finset.mem_insert.mp h).elim hwv hw),
    mul_mem hk (kpGaussLocallyNthPowers_insert_le (core_mem_kpGaussLocallyNthPowers hπ c))⟩

/-- The class map from moduli for `insert v S` to moduli for `S` of order `k` at `v`. -/
def classShift (hπ : ∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0) {k : ℕ}
    (hk : π ^ k ∈ kpGaussLocallyNthPowers S n) (C : KPGaussModulusClass K (insert v S) n) :
    KPGaussModulusClass K S n :=
  Quotient.mk _ (shiftMod hπ hk C.out)

theorem principalDivisor_classShift (hvS : v ∉ S)
    (hπ : ∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0) {k : ℕ}
    (hk : π ^ k ∈ kpGaussLocallyNthPowers S n) (C : KPGaussModulusClass K (insert v S) n) :
    principalDivisor (classShift hπ hk C).out.val v = k := by
  rw [classShift, principalDivisor_out_mk _ hvS]
  exact (principalDivisor_shift hπ k C.out hvS).trans (ite_eq_left rfl)

theorem classShift_injective
    (hπ : ∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0) {k : ℕ}
    (hk : π ^ k ∈ kpGaussLocallyNthPowers S n) : Function.Injective (classShift hπ hk) := by
  intro C₁ C₂ h
  rw [← Quotient.out_eq C₁, ← Quotient.out_eq C₂]
  refine mk_eq_of_principalDivisor_eq fun w hw => ?_
  have h' := principalDivisor_eq_of_mk_eq h (not_mem_of_not_mem_insert hw)
  change principalDivisor (π ^ k * core v n π C₁.out.val) w =
    principalDivisor (π ^ k * core v n π C₂.out.val) w at h'
  rwa [principalDivisor_shift hπ k _ (not_mem_of_not_mem_insert hw),
    principalDivisor_shift hπ k _ (not_mem_of_not_mem_insert hw),
    ite_eq_right (ne_of_not_mem_insert hw), ite_eq_right (ne_of_not_mem_insert hw)] at h'

theorem exists_classShift_eq (hvS : v ∉ S)
    (hπ : ∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0)
    (hunit : ∀ a : (v.adicCompletionIntegers K)ˣ,
      ∃ (u : kpGaussModulusUnits S n) (b : (v.adicCompletionIntegers K)ˣ),
        algebraMap K (FiniteCompletion K v) ((u.val : R[S]) : K) =
          (a.val : FiniteCompletion K v) * (b.val : FiniteCompletion K v) ^ n)
    {k : ℕ} (hk : π ^ k ∈ kpGaussLocallyNthPowers S n) (C : KPGaussModulusClass K S n)
    (hC : principalDivisor C.out.val v = k) : ∃ C', classShift hπ hk C' = C := by
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Kˣ, c₀ = (π ^ k)⁻¹ * C.out.val := ⟨_, rfl⟩
  have hc₀v : v.valuation K (c₀ : K) = 1 := by
    rw [valuation_eq_one_iff_principalDivisor, hc₀, principalDivisor_mul_apply,
      principalDivisor_inv_apply, principalDivisor_pow_apply, hπ v hvS, ite_eq_left rfl, hC]
    ring
  obtain ⟨x, hx⟩ : ∃ x, algebraMap K (FiniteCompletion K v) (c₀ : K) = x := ⟨_, rfl⟩
  have hx1 : Valued.v x = 1 := hx ▸ (valuedAdicCompletion_eq_valuation' v (c₀ : K)).trans hc₀v
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hx1
    exact zero_ne_one hx1
  let a : (v.adicCompletionIntegers K)ˣ :=
    { val := ⟨x, hx1.le⟩
      inv := ⟨x⁻¹, by rw [mem_adicCompletionIntegers, map_inv₀, hx1, inv_one]⟩
      val_inv := Subtype.ext (mul_inv_cancel₀ hx0)
      inv_val := Subtype.ext (inv_mul_cancel₀ hx0) }
  obtain ⟨u, b, hub⟩ := hunit a
  have hum : algebraMap K (FiniteCompletion K v)
      ((Units.map (algebraMap R[S] K).toMonoidHom u.val : Kˣ) : K) =
        x * ((b : v.adicCompletionIntegers K) : FiniteCompletion K v) ^ n := hub
  obtain ⟨c', hc'⟩ : ∃ c' : Kˣ,
      c' = c₀ * (Units.map (algebraMap R[S] K).toMonoidHom u.val)⁻¹ := ⟨_, rfl⟩
  have hc'pd : ∀ w ∉ S, w ≠ v → principalDivisor c' w = principalDivisor C.out.val w := by
    intro w hw hwv
    rw [hc', hc₀, principalDivisor_mul_apply, principalDivisor_mul_apply,
      principalDivisor_inv_apply, principalDivisor_inv_apply, principalDivisor_pow_apply,
      hπ w hw, ite_eq_right hwv, principalDivisor_sUnit u.val hw]
    ring
  have hc'int : (c' : K) ∈ R[(insert v S : Finset (FinitePlace K))] := mem_integer_iff_principalDivisor.mpr fun w hw => by
    rw [hc'pd w (not_mem_of_not_mem_insert hw) (ne_of_not_mem_insert hw)]
    exact KPRankTwoGaussSummability.principalDivisor_nonneg_of_mem C.out.2.1
      (not_mem_of_not_mem_insert hw)
  have hc'pow : c' ∈ kpGaussLocallyNthPowers (insert v S) n := by
    refine mem_kpGaussLocallyNthPowers_insert ?_ ?_
    · rw [hc', hc₀]
      exact mul_mem (mul_mem (inv_mem hk) C.out.2.2) (inv_mem u.2)
    · rw [mem_unitsPowIn]
      refine ⟨((b : v.adicCompletionIntegers K) : FiniteCompletion K v)⁻¹, ?_⟩
      rw [hc', Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hum, hx, mul_inv,
        ← mul_assoc, mul_inv_cancel₀ hx0, one_mul, inv_pow]
  refine ⟨Quotient.mk _ ⟨c', hc'int, hc'pow⟩, ?_⟩
  refine (mk_eq_of_principalDivisor_eq fun w hw => ?_).trans (Quotient.out_eq C)
  change principalDivisor (π ^ k * core v n π (Quotient.mk _ _ : KPGaussModulusClass K
    (insert v S) n).out.val) w = _
  rw [principalDivisor_shift hπ k _ hw]
  by_cases hwv : w = v
  · rw [ite_eq_left hwv, hwv, hC]
  · rw [ite_eq_right hwv, principalDivisor_out_mk _ (fun h => (Finset.mem_insert.mp h).elim hwv hw)]
    exact hc'pd w hw hwv

end Insert

section Hecke

variable {n : ℕ}

theorem localCharacter_eq_prod {S : Finset (FinitePlace K)} {φ : KPGaussSeriesCharacter K S n}
    {χ : HeckeCharacter K} (hχ : φ.IsHeckeExtension χ) (x : KPGaussLocalPowerGroup K S n)
    (a : (w : ↥S) → (FiniteCompletion K w.val)ˣ)
    (b : (w : InfinitePlace K) → (InfiniteCompletion K w)ˣ)
    (ha : ∀ w, ((x.1 w : unitsPow (FiniteCompletion K w.val) n) :
      (FiniteCompletion K w.val)ˣ) = a w ^ n)
    (hb : ∀ w, ((x.2 w : unitsPow (InfiniteCompletion K w) n) :
      (InfiniteCompletion K w)ˣ) = b w ^ n) :
    φ.localCharacter x = (∏ w : ↥S, χ.finiteComponent w.val (a w)) *
      ∏ w : InfinitePlace K, χ.infiniteComponent w (b w) := by
  obtain ⟨-, h2⟩ := hχ
  rw [h2 a b]
  congr 1
  exact Prod.ext (funext fun w => Subtype.ext (ha w)) (funext fun w => Subtype.ext (hb w))

variable [DecidableEq (FinitePlace K)] {S : Finset (FinitePlace K)} {v : FinitePlace K}

omit [NumberField K] in
theorem prod_coe_sort_insert {M : Type*} [CommMonoid M] (hvS : v ∉ S) (f : ↥(insert v S) → M) :
    ∏ w : ↥(insert v S), f w =
      f ⟨v, Finset.mem_insert_self v S⟩ * ∏ w : ↥S, f ⟨w.1, Finset.mem_insert_of_mem w.2⟩ := by
  let g : FinitePlace K → M := fun w => if h : w ∈ insert v S then f ⟨w, h⟩ else 1
  have hg : ∀ (w : FinitePlace K) (h : w ∈ insert v S), g w = f ⟨w, h⟩ := fun w h => by
    simp only [g, h, dite_true]
  calc ∏ w : ↥(insert v S), f w = ∏ w : ↥(insert v S), g w.1 :=
        Finset.prod_congr rfl fun w _ => (hg w.1 w.2).symm
    _ = ∏ w ∈ insert v S, g w := Finset.prod_coe_sort _ g
    _ = g v * ∏ w ∈ S, g w := Finset.prod_insert hvS
    _ = g v * ∏ w : ↥S, g w.1 := by rw [Finset.prod_coe_sort S g]
    _ = _ := by
      congr 1
      · exact hg v (Finset.mem_insert_self v S)
      · exact Finset.prod_congr rfl fun w _ => hg w.1 (Finset.mem_insert_of_mem w.2)

/-- A field element that is an `n`-th power at `insert v S` and at infinity and a unit at `v`
has the same value under two characters with a common Hecke extension. -/
theorem onDiagonal_insert [NeZero n] (hvS : v ∉ S) {φ : KPGaussSeriesCharacter K S n}
    {φ' : KPGaussSeriesCharacter K (insert v S) n} {χ : HeckeCharacter K}
    (hχ : φ.IsHeckeExtension χ) (hχ' : φ'.IsHeckeExtension χ) {a : Kˣ}
    (ha : a ∈ kpGaussLocallyNthPowers (insert v S) n) (hav : v.valuation K (a : K) = 1) :
    φ'.onDiagonal ⟨a, ha⟩ = φ.onDiagonal ⟨a, kpGaussLocallyNthPowers_insert_le ha⟩ := by
  have hunr : χ.IsUnramifiedAt v := by
    obtain ⟨h1, -⟩ := hχ
    exact h1 v hvS
  have ha' := ha
  simp only [kpGaussLocallyNthPowers, Subgroup.mem_inf, Subgroup.mem_iInf] at ha'
  have hfin : ∀ w : ↥(insert v S), ∃ r : (FiniteCompletion K w.val)ˣ,
      Units.map (algebraMap K (FiniteCompletion K w.val)).toMonoidHom a = r ^ n := fun w =>
    let ⟨r, hr⟩ := mem_unitsPow.mp (Subgroup.mem_comap.mp (ha'.1 w))
    ⟨r, hr.symm⟩
  have hinf : ∀ w : InfinitePlace K, ∃ s : (InfiniteCompletion K w)ˣ,
      Units.map (algebraMap K (InfiniteCompletion K w)).toMonoidHom a = s ^ n := fun w =>
    let ⟨s, hs⟩ := mem_unitsPow.mp (Subgroup.mem_comap.mp (ha'.2 w))
    ⟨s, hs.symm⟩
  choose r hr using hfin
  choose s hs using hinf
  have e' := localCharacter_eq_prod hχ' (kpGaussLocalPowerDiagonal ⟨a, ha⟩) r s
    (fun w => hr w) (fun w => hs w)
  have e := localCharacter_eq_prod hχ
    (kpGaussLocalPowerDiagonal ⟨a, kpGaussLocallyNthPowers_insert_le ha⟩)
    (fun w => r ⟨w.1, Finset.mem_insert_of_mem w.2⟩) s (fun w => hr ⟨w.1, Finset.mem_insert_of_mem w.2⟩) (fun w => hs w)
  unfold KPGaussSeriesCharacter.onDiagonal
  rw [e', e, prod_coe_sort_insert hvS (fun w => χ.finiteComponent w.1 (r w))]
  have hrv : Valued.v ((r ⟨v, Finset.mem_insert_self v S⟩ : (FiniteCompletion K v)ˣ) :
      FiniteCompletion K v) = 1 := by
    apply valued_eq_one_of_pow_eq_one (NeZero.ne n)
    rw [← map_pow, ← Units.val_pow_eq_pow_val, ← hr]
    exact (valuedAdicCompletion_eq_valuation' v (a : K)).trans hav
  have hχv : χ.finiteComponent v (r ⟨v, Finset.mem_insert_self v S⟩) = 1 :=
    hunr _ (Langlands.Global.HeckeCharacter.mem_units_of_valued_eq_one hrv)
  change χ.finiteComponent v (r ⟨v, Finset.mem_insert_self v S⟩) * _ * _ = _
  rw [hχv, one_mul]

variable {π : Kˣ} [NeZero n] (hζ : (primitiveRoots n K).Nonempty)

theorem term_classShift [NumberField.IsTotallyComplex K]
    (htame : ∀ w ∉ S, Sum.inl w ∈ kpNumberFieldTamePlaces (K := K) n)
    (ε : rootsOfUnity n K →* ℂˣ) {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (X : R[S]) (φ : KPGaussSeriesCharacter K S n)
    (T : KPGaussRepresentativeFamily ψ S n X)
    (hπ : ∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0) {k : ℕ}
    (hk : π ^ k ∈ kpGaussLocallyNthPowers S n) (C : KPGaussModulusClass K (insert v S) n) :
    kpGaussDirichletTerm hζ ε ψ X φ T (classShift hπ hk C) =
      gaussProd hζ S ε ψ (X : K) (π ^ k * core v n π C.out.val) *
        ((φ.onDiagonal ⟨π ^ k, hk⟩ : ℂ) * (φ.onDiagonal ⟨core v n π C.out.val,
          kpGaussLocallyNthPowers_insert_le (core_mem_kpGaussLocallyNthPowers hπ C.out)⟩ : ℂ)) := by
  refine (kpGaussDirichletTerm_eq_of_mk_eq hζ htame ε hψ X φ T (C := classShift hπ hk C)
    (c := shiftMod hπ hk C.out) rfl).trans ?_
  rw [← Units.val_mul, ← onDiagonal_mul]
  rfl

theorem term_insert [NumberField.IsTotallyComplex K] (hvS : v ∉ S)
    (htame : ∀ w ∉ insert v S, Sum.inl w ∈ kpNumberFieldTamePlaces (K := K) n)
    (ε : rootsOfUnity n K →* ℂˣ) {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ (insert v S))
    (X : R[(insert v S : Finset (FinitePlace K))]) {φ : KPGaussSeriesCharacter K S n}
    {φ' : KPGaussSeriesCharacter K (insert v S) n} {χ : HeckeCharacter K}
    (hχ : φ.IsHeckeExtension χ) (hχ' : φ'.IsHeckeExtension χ)
    (T : KPGaussRepresentativeFamily ψ (insert v S) n X)
    (hπ : ∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0)
    (C : KPGaussModulusClass K (insert v S) n) :
    kpGaussDirichletTerm hζ ε ψ X φ' T C =
      gaussProd hζ (insert v S) ε ψ (X : K) (core v n π C.out.val) *
        (φ.onDiagonal ⟨core v n π C.out.val,
          kpGaussLocallyNthPowers_insert_le (core_mem_kpGaussLocallyNthPowers hπ C.out)⟩ : ℂ) := by
  rw [kpGaussDirichletTerm_eq_of_mk_eq hζ htame ε hψ X φ' T (Quotient.out_eq C)]
  have hU := KPRankTwoGaussHecke.pow_mem_kpGaussModulusUnits (S := insert v S) (n := n)
    (primeUnit hπ ^ (-(principalDivisor C.out.val v / (n : ℤ))))
  have h1 : gaussProd hζ (insert v S) ε ψ (X : K) (core v n π C.out.val) =
      gaussProd hζ (insert v S) ε ψ (X : K) C.out.val := by
    rw [core_eq_mul_sUnit hπ]
    exact gaussProd_mul_sUnit hζ htame ε hψ X C.out.2.1 hU
  have h2 : ∀ y : kpGaussLocallyNthPowers (insert v S) n,
      (y : Kˣ) = core v n π C.out.val → φ'.onDiagonal y = φ'.onDiagonal ⟨C.out.val, C.out.2.2⟩ := by
    rintro ⟨y, hy⟩ hyc
    change y = _ at hyc
    rw [core_eq_mul_sUnit hπ] at hyc
    subst hyc
    exact onDiagonal_mul_sUnit φ' C.out.2.2 hU hy
  rw [h1, ← onDiagonal_insert hvS hχ hχ' (core_mem_kpGaussLocallyNthPowers hπ C.out)
    (valuation_core hvS hπ C.out),
    h2 ⟨core v n π C.out.val, core_mem_kpGaussLocallyNthPowers hπ C.out⟩ rfl]

end Hecke



end Langlands.KazhdanPatterson.KPRankTwoGaussPrime
