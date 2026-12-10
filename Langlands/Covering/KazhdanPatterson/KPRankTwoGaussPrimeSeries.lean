import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussPrimeClasses

/-! # Splitting the rank-two Gauss sum series by the order at a prime -/

noncomputable section

set_option autoImplicit false

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.Global Langlands.Global.HeckeDivisor
open Langlands.GaloisCohomology (unitsPow mem_unitsPow unitsPowIn mem_unitsPowIn
  unitsPow_le_unitsPowIn)
open scoped NumberField

universe u

namespace Langlands.KazhdanPatterson.KPRankTwoGaussPrime

open KPRankTwoGaussFactor

variable {K : Type u} [Field K] [NumberField K]

local notation "R[" S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

/-- An `n`-th power in `Kˣ` is an `n`-th power at every place of `S` and at infinity. -/
theorem pow_mem_locallyNthPowers (a : Kˣ) (S : Finset (FinitePlace K)) (n : ℕ) :
    a ^ n ∈ kpGaussLocallyNthPowers S n := by
  have ha : a ^ n ∈ unitsPow K n := mem_unitsPow.mpr ⟨a, rfl⟩
  exact Subgroup.mem_inf.mpr
    ⟨Subgroup.mem_iInf.mpr fun _ => unitsPow_le_unitsPowIn _ _ _ ha,
      Subgroup.mem_iInf.mpr fun _ => unitsPow_le_unitsPowIn _ _ _ ha⟩

section Split

variable {n : ℕ} {S : Finset (FinitePlace K)} {v : FinitePlace K}

/-- The order at `v` of the chosen representative of a modulus class. -/
def ordAt (v : FinitePlace K) (C : KPGaussModulusClass K S n) : ℕ :=
  (principalDivisor C.out.val v).toNat

theorem principalDivisor_eq_ordAt (hvS : v ∉ S) (C : KPGaussModulusClass K S n) :
    principalDivisor C.out.val v = ordAt v C :=
  (Int.toNat_of_nonneg
    (KPRankTwoGaussSummability.principalDivisor_nonneg_of_mem C.out.2.1 hvS)).symm

variable [DecidableEq (FinitePlace K)] {π : Kˣ}

theorem ordAt_classShift (hvS : v ∉ S)
    (hπ : ∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0) {k : ℕ}
    (hk : π ^ k ∈ kpGaussLocallyNthPowers S n) (C : KPGaussModulusClass K (insert v S) n) :
    ordAt v (classShift hπ hk C) = k := by
  rw [ordAt, principalDivisor_classShift hvS hπ hk C, Int.toNat_natCast]

/-- Summing over the classes of order `k` at `v` is summing over the image of `classShift`. -/
theorem tsum_ite_eq_tsum_classShift (hvS : v ∉ S)
    (hπ : ∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0)
    (hunit : ∀ a : (v.adicCompletionIntegers K)ˣ,
      ∃ (u : kpGaussModulusUnits S n) (b : (v.adicCompletionIntegers K)ˣ),
        algebraMap K (FiniteCompletion K v) ((u.val : R[S]) : K) =
          (a.val : FiniteCompletion K v) * (b.val : FiniteCompletion K v) ^ n)
    {k : ℕ} (hk : π ^ k ∈ kpGaussLocallyNthPowers S n) (f : KPGaussModulusClass K S n → ℂ) :
    ∑' C, (if ordAt v C = k then f C else 0) = ∑' C', f (classShift hπ hk C') := by
  have hsupp : Function.support (fun C => if ordAt v C = k then f C else 0) ⊆
      Set.range (classShift hπ hk) := by
    intro C hC
    have hCk : ordAt v C = k := by
      by_contra h
      exact hC (ite_eq_right h)
    exact exists_classShift_eq hvS hπ hunit hk C (by rw [principalDivisor_eq_ordAt hvS C, hCk])
  refine ((classShift_injective hπ hk).tsum_eq hsupp).symm.trans (tsum_congr fun C' => ?_)
  rw [ordAt_classShift hvS hπ hk C', ite_eq_left rfl]

theorem sum_range_ite_mul_eq {α : Type*} [AddCommMonoid α] {n m j₀ : ℕ} (hn : 0 < n)
    (hj : j₀ < m) (a : α) :
    ∑ j ∈ Finset.range m, (if n * j₀ = n * j then a else 0) = a := by
  rw [Finset.sum_eq_single j₀]
  · rw [ite_eq_left rfl]
  · intro j _ hj'
    rw [ite_eq_right]
    intro h
    exact hj' (Nat.eq_of_mul_eq_mul_left hn h).symm
  · intro h
    exact absurd (Finset.mem_range.mpr hj) h

variable [NeZero n] (hζ : (primitiveRoots n K).Nonempty)

theorem term_eq_zero [NumberField.IsTotallyComplex K] (hvS : v ∉ S)
    (hπ : ∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0) (hπS : (π : K) ∈ R[S])
    (htame : ∀ w ∉ S, Sum.inl w ∈ kpNumberFieldTamePlaces (K := K) n)
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε) {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (X : R[S]) {ℓ : ℕ}
    (hXv : v.valuation K (X : K) = WithZero.exp (-(ℓ : ℤ))) (φ : KPGaussSeriesCharacter K S n)
    (T : KPGaussRepresentativeFamily ψ S n X) (C : KPGaussModulusClass K S n)
    (hk1 : 1 ≤ ordAt v C) (hk : (ordAt v C ≤ ℓ ∧ ¬ n ∣ ordAt v C) ∨ ℓ + 2 ≤ ordAt v C) :
    kpGaussDirichletTerm hζ ε ψ X φ T C = 0 := by
  rw [kpGaussDirichletTerm_eq_of_mk_eq hζ htame ε hψ X φ T (Quotient.out_eq C)]
  have hc₀ : v.valuation K (((π ^ ordAt v C)⁻¹ * C.out.val : Kˣ) : K) = 1 := by
    rw [valuation_eq_one_iff_principalDivisor, principalDivisor_mul_apply,
      principalDivisor_inv_apply, principalDivisor_pow_apply, hπ v hvS, ite_eq_left rfl,
      principalDivisor_eq_ordAt hvS C]
    ring
  have h0 : gaussProd hζ S ε ψ (X : K) C.out.val = 0 := by
    have := gaussProd_pow_mul_eq_zero hζ hvS hπ hπS htame ε hε hψ (X : K) hXv hc₀ hk1 hk
    rwa [mul_inv_cancel_left] at this
  rw [h0, zero_mul]

/-- A term of the series is the sum of its parts of order `n * j` (`n * j ≤ ℓ`) and of
order `ℓ + 1` at `v`: all other parts vanish. -/
theorem term_eq_sum_ite [NumberField.IsTotallyComplex K] (hvS : v ∉ S)
    (hπ : ∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0) (hπS : (π : K) ∈ R[S])
    (htame : ∀ w ∉ S, Sum.inl w ∈ kpNumberFieldTamePlaces (K := K) n)
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε) {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (X : R[S]) {ℓ : ℕ}
    (hXv : v.valuation K (X : K) = WithZero.exp (-(ℓ : ℤ))) (φ : KPGaussSeriesCharacter K S n)
    (T : KPGaussRepresentativeFamily ψ S n X) (C : KPGaussModulusClass K S n) :
    kpGaussDirichletTerm hζ ε ψ X φ T C =
      ∑ j ∈ Finset.range (ℓ / n + 1),
          (if ordAt v C = n * j then kpGaussDirichletTerm hζ ε ψ X φ T C else 0) +
        (if ordAt v C = ℓ + 1 then kpGaussDirichletTerm hζ ε ψ X φ T C else 0) := by
  by_cases h0 : kpGaussDirichletTerm hζ ε ψ X φ T C = 0
  · simp only [h0, ite_self, Finset.sum_const_zero, add_zero]
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hcase : (ordAt v C ≤ ℓ ∧ n ∣ ordAt v C) ∨ ordAt v C = ℓ + 1 := by
    by_contra hne
    push Not at hne
    apply h0
    have hk1 : 1 ≤ ordAt v C := by
      by_contra h
      have h' : ordAt v C = 0 := by omega
      exact hne.1 (by omega) (by rw [h']; exact dvd_zero n)
    refine term_eq_zero hζ hvS hπ hπS htame ε hε hψ X hXv φ T C hk1 ?_
    by_cases hkl : ordAt v C ≤ ℓ
    · exact Or.inl ⟨hkl, hne.1 hkl⟩
    · exact Or.inr (by omega)
  rcases hcase with ⟨hkl, j₀, hj₀⟩ | hkl
  · have hj₀m : j₀ < ℓ / n + 1 :=
      Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hn).mpr (by rw [mul_comm, ← hj₀]; exact hkl))
    have hne : ¬ ordAt v C = ℓ + 1 := by omega
    rw [ite_eq_right hne, add_zero, hj₀, sum_range_ite_mul_eq hn hj₀m]
  · have hzero : ∑ j ∈ Finset.range (ℓ / n + 1),
        (if ordAt v C = n * j then kpGaussDirichletTerm hζ ε ψ X φ T C else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => ite_eq_right fun h => by
        have hle := (Nat.mul_le_mul_left n
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans (Nat.mul_div_le ℓ n)
        rw [← h] at hle
        omega
    rw [hzero, ite_eq_left hkl, zero_add]

omit [NeZero n] in
theorem valuation_core_le_one
    (hπ : ∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0)
    (C : KPGaussModulusClass K (insert v S) n) {w : FinitePlace K} (hw : w ∉ insert v S) :
    w.valuation K (core v n π C.out.val : K) ≤ 1 := by
  rw [valuation_eq_exp_principalDivisor_unit, ← WithZero.exp_zero, WithZero.exp_le_exp,
    neg_nonpos,
    principalDivisor_core hπ (dvd_principalDivisor_modulus C.out) (not_mem_of_not_mem_insert hw),
    ite_eq_right (ne_of_not_mem_insert hw)]
  exact KPRankTwoGaussSummability.principalDivisor_nonneg_of_mem C.out.2.1 hw

/-- The series of `φ` over the moduli for `S`, split by the order at `v`. The classes of order
`n * j ≤ ℓ` give the series over `insert v S` with numerator `X`, those of order `ℓ + 1` the
series with numerator `X π ^ (n - 2 (ℓ + 1))`, and all other classes contribute zero. -/
theorem tsum_term_eq [NumberField.IsTotallyComplex K] (hvS : v ∉ S)
    (hπ : ∀ w ∉ S, principalDivisor π w = if w = v then 1 else 0) (hπS : (π : K) ∈ R[S])
    (htame : ∀ w ∉ S, Sum.inl w ∈ kpNumberFieldTamePlaces (K := K) n)
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε) {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (hunit : ∀ a : (v.adicCompletionIntegers K)ˣ,
      ∃ (u : kpGaussModulusUnits S n) (b : (v.adicCompletionIntegers K)ˣ),
        algebraMap K (FiniteCompletion K v) ((u.val : R[S]) : K) =
          (a.val : FiniteCompletion K v) * (b.val : FiniteCompletion K v) ^ n)
    (X : R[S]) {ℓ : ℕ} (hXv : v.valuation K (X : K) = WithZero.exp (-(ℓ : ℤ)))
    (hπn : π ^ n ∈ kpGaussLocallyNthPowers S n)
    (hπpow : π ^ (ℓ + 1) ∈ kpGaussLocallyNthPowers S n)
    {φ : KPGaussSeriesCharacter K S n} {φ' : KPGaussSeriesCharacter K (insert v S) n}
    {χ : HeckeCharacter K} (hχ : φ.IsHeckeExtension χ) (hχ' : φ'.IsHeckeExtension χ)
    (T : KPGaussRepresentativeFamily ψ S n X)
    (hsum : Summable fun C => ‖kpGaussDirichletTerm hζ ε ψ X φ T C‖)
    (X₁ X₂ : R[(insert v S : Finset (FinitePlace K))]) (hX₁ : (X₁ : K) = X)
    (hX₂ : (X₂ : K) = (X : K) * (π : K) ^ ((n : ℤ) - 2 * (ℓ + 1)))
    (T₁ : KPGaussRepresentativeFamily ψ (insert v S) n X₁)
    (T₂ : KPGaussRepresentativeFamily ψ (insert v S) n X₂) :
    ∑' C, kpGaussDirichletTerm hζ ε ψ X φ T C =
      (∑ j ∈ Finset.range (ℓ / n + 1),
        (if n * j = 0 then 1 else
          ((Ideal.absNorm v.asIdeal ^ (n * j) - Ideal.absNorm v.asIdeal ^ (n * j - 1) : ℕ) : ℂ)) *
          (φ.onDiagonal ⟨π ^ n, hπn⟩ : ℂ) ^ j) *
        ∑' C', kpGaussDirichletTerm hζ ε ψ X₁ φ' T₁ C' +
      ((Ideal.absNorm v.asIdeal ^ ℓ : ℕ) : ℂ) *
        gaussLocalK hζ S (ε ^ (ℓ + 1)) ψ ((X : K) / (π : K) ^ ℓ) π v *
        (φ.onDiagonal ⟨π ^ (ℓ + 1), hπpow⟩ : ℂ) *
        ∑' C', kpGaussDirichletTerm hζ ε ψ X₂ φ' T₂ C' := by
  have hψ' := isKPRankTwoGaussAdditiveCharacter_mono hψ (Finset.subset_insert v S)
  have htame' : ∀ w ∉ insert v S, Sum.inl w ∈ kpNumberFieldTamePlaces (K := K) n :=
    fun w hw => htame w (not_mem_of_not_mem_insert hw)
  have hXS : ∀ w ∉ S, w.valuation K (X : K) ≤ 1 := fun w hw => X.2 w hw
  have hpj : ∀ j : ℕ, π ^ (n * j) ∈ kpGaussLocallyNthPowers S n := fun j => by
    rw [mul_comm, pow_mul]
    exact pow_mem_locallyNthPowers (π ^ j) S n
  have hkℓ : ∀ j ∈ Finset.range (ℓ / n + 1), n * j ≤ ℓ := fun j hj =>
    (Nat.mul_le_mul_left n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans
      (Nat.mul_div_le ℓ n)
  have hz : ∀ j : ℕ, (φ.onDiagonal ⟨π ^ (n * j), hpj j⟩ : ℂ) =
      (φ.onDiagonal ⟨π ^ n, hπn⟩ : ℂ) ^ j := by
    intro j
    rw [← Units.val_pow_eq_pow_val]
    congr 1
    change onDiagonalHom φ _ = onDiagonalHom φ _ ^ j
    rw [← map_pow]
    congr 1
    exact Subtype.ext (by rw [Subgroup.coe_pow]; exact pow_mul π n j)
  have hs : ∀ m : ℕ, Summable fun C =>
      if ordAt v C = m then kpGaussDirichletTerm hζ ε ψ X φ T C else 0 := fun m =>
    Summable.of_norm_bounded hsum fun C => by
      split_ifs
      · exact le_rfl
      · rw [norm_zero]
        exact norm_nonneg _
  calc ∑' C, kpGaussDirichletTerm hζ ε ψ X φ T C
      = ∑' C, (∑ j ∈ Finset.range (ℓ / n + 1),
            (if ordAt v C = n * j then kpGaussDirichletTerm hζ ε ψ X φ T C else 0) +
          (if ordAt v C = ℓ + 1 then kpGaussDirichletTerm hζ ε ψ X φ T C else 0)) :=
        tsum_congr fun C => term_eq_sum_ite hζ hvS hπ hπS htame ε hε hψ X hXv φ T C
    _ = ∑ j ∈ Finset.range (ℓ / n + 1), ∑' C,
            (if ordAt v C = n * j then kpGaussDirichletTerm hζ ε ψ X φ T C else 0) +
          ∑' C, (if ordAt v C = ℓ + 1 then kpGaussDirichletTerm hζ ε ψ X φ T C else 0) := by
        rw [Summable.tsum_add
            (summable_sum (s := Finset.range (ℓ / n + 1)) fun j _ => hs (n * j)) (hs (ℓ + 1)),
          Summable.tsum_finsetSum fun j _ => hs (n * j)]
    _ = ∑ j ∈ Finset.range (ℓ / n + 1), ∑' C',
            kpGaussDirichletTerm hζ ε ψ X φ T (classShift hπ (hpj j) C') +
          ∑' C', kpGaussDirichletTerm hζ ε ψ X φ T (classShift hπ hπpow C') := by
        rw [tsum_ite_eq_tsum_classShift hvS hπ hunit hπpow]
        congr 1
        exact Finset.sum_congr rfl fun j _ =>
          tsum_ite_eq_tsum_classShift hvS hπ hunit (hpj j) _
    _ = _ := by
        rw [Finset.sum_mul]
        congr 1
        · refine Finset.sum_congr rfl fun j hj => ?_
          rw [← tsum_mul_left]
          refine tsum_congr fun C' => ?_
          rw [term_classShift hζ htame ε hψ X φ T hπ (hpj j) C',
            gaussProd_pow_mul_of_dvd hζ hvS hπ htame ε hψ hXS hXv (valuation_core hvS hπ C'.out)
              (hkℓ j hj) (dvd_mul_right n j),
            term_insert hζ hvS htame' ε hψ' X₁ hχ hχ' T₁ hπ C', hX₁, hz j]
          ring
        · rw [← tsum_mul_left]
          refine tsum_congr fun C' => ?_
          rw [term_classShift hζ htame ε hψ X φ T hπ hπpow C',
            gaussProd_pow_mul_critical hζ hvS hπ htame ε hψ hXS hXv (valuation_core hvS hπ C'.out)
              (kpGaussLocallyNthPowers_insert_le (core_mem_kpGaussLocallyNthPowers hπ C'.out))
              (fun w hw => valuation_core_le_one hπ C' hw),
            term_insert hζ hvS htame' ε hψ' X₂ hχ hχ' T₂ hπ C', hX₂]
          ring

end Split

end Langlands.KazhdanPatterson.KPRankTwoGaussPrime
