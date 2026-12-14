import Langlands.Covering.KazhdanPatterson.KPPrimeShiftWeyl
import Langlands.Covering.KazhdanPatterson.KPUnitHeckeFactorial

/-! # The unit orbital identity for odd covering degree -/

noncomputable section

namespace Langlands.KazhdanPatterson

open KTheory ValuativeRel CharZeroLocalField LocalField JacquetLanglands
open GeneralLinearGroup (integralSubgroup)
open AffineGeneric IntegralMatrixReduction

/-- The shift sign in prime dimensions two and three for even covering degree. -/
def KPSmallPrimeShiftSign (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [CharZero L] (d n : ℕ) : Prop :=
  ∀ (g s u : GeneralLinear d L) (x : Lˣ),
    IsTopologicalJordanDecomposition (residueChar L) g s u →
    s ∈ integralSubgroup (Fin d) 𝒪[L] → u ∈ integralSubgroup (Fin d) 𝒪[L] →
    IsRegularSemisimple (g ^ n) → s.val ^ n = algebraMap L _ x → Irreducible s.val.charpoly →
    Irreducible (reduce g.val).charpoly →
    ∀ (π : 𝒪[L]) (a : ℕ) (η : L) (b : GeneralLinear d L), Irreducible π →
      valuation L (η - 1) < 1 → b ∈ integralSubgroup (Fin d) 𝒪[L] →
      Irreducible (reduce b.val).charpoly → u.val = η • (1 + (π : L) ^ a • b.val) →
      kpStarSign g = (-1 : ℤˣ) ^ ((d - 1) * a)

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {n r : ℕ} [NeZero n]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [NeZero n] in
private theorem map_sign_neg (he : Even n) (ε : rootsOfUnity n F →* ℂˣ)
    (hε : Function.Injective ε) : (ε (kpSignRootOfUnity he (-1)) : ℂ) = -1 := by
  have hs : (ε (kpSignRootOfUnity he (-1)) : ℂ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, ← map_pow, Int.units_sq, map_one, map_one,
      Units.val_one]
  refine (sq_eq_one_iff.mp hs).resolve_left fun h => ?_
  have heq : kpSignRootOfUnity (F := F) he (-1) = 1 := hε (by rw [map_one]; exact Units.ext h)
  have hval := congrArg (fun z : rootsOfUnity n F => (z.val : F)) heq
  change ((Int.castRingHom F) (-1)) = 1 at hval
  norm_num at hval

set_option maxHeartbeats 1000000 in
/-- For even degree, only two sign identities in ranks at most three are needed. -/
theorem kpUnitHeckeComparison_of_smallSigns (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (ε : rootsOfUnity n F →* ℂˣ) (hε : Function.Injective ε)
    (hnAbs : residueNormalizedAbsoluteValue F (n : F) = 1)
    (hc : n.Coprime (((Finset.range (r + 1)).filter (fun k => 1 < k ∧ ¬ k.Prime)).lcm id))
    (hs : Even n → 2 ≤ r → r ≤ 3 → KPFactorStarSign F r n)
    (hp : Even n → ∀ (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
      [IsNonarchimedeanLocalField L] [CharZero L], n.Coprime (residueChar L) →
      (primitiveRoots n L).Nonempty → ∀ d : ℕ, d.Prime → d ≤ 3 → d ∣ n →
      KPSmallPrimeShiftSign L d n) : KPUnitHeckeComparison r hn H ε := by
  apply kpUnitHeckeComparison_of_primeFactors hn hζ H hH ε hnAbs hc hs
  intro k hk _ L _ _ _ _ _ _ _ _ _ d hd hdv hdr _ hζL g s u x hj hS hu hr hx hir
  have hge := vle_of_residueNormalizedAbsoluteValue_le F (x := (1 : F)) (y := (n : F))
    (by rw [hnAbs, map_one])
  have hv := (Valuation.Compatible.vle_iff_le (v := valuation F) (1 : F) (n : F)).1 hge
  rw [map_one] at hv
  have hnu : valuation L (n : L) = 1 := by
    refine le_antisymm (valuation_natCast_le_one _ _) (not_lt.mp ?_)
    rw [← map_natCast (algebraMap F L), Valuation.HasExtension.val_map_lt_one_iff (valuation F)
      (valuation L)]
    exact not_lt.mpr hv
  have hnp : n.Coprime (residueChar L) := by
    apply Nat.Coprime.symm
    apply (residueChar_prime L).coprime_iff_not_dvd.mpr
    rintro ⟨a, ha⟩
    rw [ha, Nat.cast_mul, map_mul] at hnu
    exact (valuation_residueChar_lt_one L).not_ge (hnu.ge.trans (mul_le_of_le_one_right zero_le
      (valuation_natCast_le_one L a)))
  obtain ⟨hirg, π, a, η, b, hπ, hη, hb, hirb, he, hshift⟩ :=
    kpPrimeJordanShift hζ hζL k ε hc hk hε hnu d hd hdr g s u x hj hS hu hr hx hir
  have hg := hj.1.symm ▸ Subgroup.mul_mem _ hS hu
  have hw := kpPrimeShiftWeyl hd.pos hnp g s u x hj hg hu hr hx hirg π a η b hπ hη hb hirb he
  apply hshift
  rw [← Int.natCast_mul, zpow_natCast]
  split_ifs with hev
  · have hd3 : d ≤ 3 := by
      by_contra h
      refine Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) (even_iff_two_dvd.mp hev)
        ((by decide : 2 ∣ 4).trans ?_) hc
      exact Finset.dvd_lcm (f := id) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by decide, by decide⟩)
    have hsign := hp hev L hnp hζL d hd hd3 hdv g s u x hj hS hu hr hx hir hirg π a η b hπ hη hb hirb he
    rw [hsign, map_pow, map_pow, ← map_sign_neg hev ε hε, ← Units.val_pow_eq_pow_val,
      mul_assoc, ← mul_assoc (↑(_ : ℂˣ) : ℂ), ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    exact hw
  · obtain ⟨m, hm⟩ := Odd.of_dvd_nat (Nat.not_even_iff_odd.mp hev) hdv
    have heven : Even (d - 1) := ⟨m, by omega⟩
    rw [(heven.mul_right a).neg_one_pow, map_one, inv_one, Units.val_one, mul_one, one_mul]
    exact hw

/-- The unit orbital comparison for odd degree in the composite-coprime range. -/
def KPUnitHeckeOdd (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (r n : ℕ) [NeZero n] : Prop :=
  Odd n → n.Coprime (((Finset.range (r + 1)).filter (fun k => 1 < k ∧ ¬ k.Prime)).lcm id) →
  residueNormalizedAbsoluteValue F (n : F) = 1 →
  ∀ (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹) →
    ∀ ε : rootsOfUnity n F →* ℂˣ, Function.Injective ε → KPUnitHeckeComparison r hn H ε

theorem kpUnitHeckeOdd : KPUnitHeckeOdd F r n := by
  intro ho hc ha hn hζ H hH ε hε
  exact kpUnitHeckeComparison_of_smallSigns hn hζ H hH ε hε ha hc
    (fun he => (Nat.not_even_iff_odd.mpr ho he).elim) (fun he => (Nat.not_even_iff_odd.mpr ho he).elim)

end Langlands.KazhdanPatterson
