import Langlands.Covering.KazhdanPatterson.KPIntegralFactorAssembly
import Langlands.Group.GL.BruhatNormalForm

/-! # The unit orbital identity for covering degree prime to the rank factorial -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa KTheory ValuativeRel CharZeroLocalField LocalField
open GeneralLinearGroup (integralSubgroup)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

/-- The unit orbital identity in the Steinberg model, with the compatibility of the
coefficient and scalar characters used for passing from integral to central support. -/
def KPUnitHeckeComparison {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (r : ℕ) {n : ℕ} (hn : (n : F) ≠ 0)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (ε : rootsOfUnity n F →* ℂˣ) : Prop :=
  ∀ (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let κ := steinbergKPCocycle hc ψ n hn hA H 0
    let σ := κ.pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection σ)), IsKPNormalizedIntegralSplitData σ D hn →
    ∀ (χt : Subgroup.center σ.Extension →* ℂˣ) (χ : Fˣ →* ℂˣ),
    (∀ a, χt ⟨inl σ a, σ.inl_mem_center a⟩ = ε a) →
    (∀ a, χt ⟨scalarPowerLift σ n a, scalarPowerLift_mem_center σ n hA a⟩ = χ a) →
    ∀ (φ : GeneralLinear r F → ℂ) (φt : σ.Extension → ℂ),
    IsSphericalCosetFunction (integralSubgroup (Fin r) (FML.ringOfIntegers F)) scalar χ 1 1 φ →
    IsSphericalCosetFunction D.lift.range (Subgroup.center σ.Extension).subtype χt 1 1 φt →
    ∀ ξ : GeneralLinear r F, JacquetLanglands.IsRegularSemisimple (ξ ^ n) →
      KPHeckeIntegralIdentity σ φ φt ξ (kpTwistedStarMap hn κ H c ξ)

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} [NeZero n]

omit [NeZero n] in
private theorem degree_coprime_residueChar (hnAbs : residueNormalizedAbsoluteValue F (n : F) = 1) :
    n.Coprime (residueChar F) := by
  have hge := vle_of_residueNormalizedAbsoluteValue_le F (x := (1 : F)) (y := (n : F))
    (by rw [hnAbs, map_one])
  have hv := (Valuation.Compatible.vle_iff_le (v := valuation F) (1 : F) (n : F)).1 hge
  rw [map_one] at hv
  apply Nat.Coprime.symm
  apply (residueChar_prime F).coprime_iff_not_dvd.mpr
  rintro ⟨a, ha⟩
  rw [ha, Nat.cast_mul, map_mul] at hv
  exact (valuation_residueChar_lt_one F).not_ge (hv.trans (mul_le_of_le_one_right zero_le
    (valuation_natCast_le_one F a)))

variable (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (ε : rootsOfUnity n F →* ℂˣ)

include hζ hH in
/-- In ranks zero and one all elements are diagonal. -/
theorem kpUnitHeckeComparison_of_le_one (hr : r ≤ 1) : KPUnitHeckeComparison r hn H ε := by
  intro hA c hc ψ hψ κ σ D hD χt χ _ hχ φ φt hφ hφt ξ hξ
  apply kpHeckeIntegralIdentity_unit_of_diagonal_conj hn hζ hA H c hH hc ψ hψ D hD
    χt χ hχ φ φt hφ hφt ξ hξ
  obtain ⟨d, hd⟩ := BruhatNormalForm.exists_diagonalUnits_of_isDiag (g := ξ)
    (fun i j hij => False.elim (hij (Fin.ext (by omega))))
  exact ⟨1, d, by simpa using hd⟩

include hH in
set_option maxHeartbeats 800000 in
/-- Reduction in the composite-coprime range, for either orientation of the Hilbert pairing. -/
theorem kpUnitHeckeComparison_of_primeFactors [CharZero F]
    (hnAbs : residueNormalizedAbsoluteValue F (n : F) = 1)
    (hc' : n.Coprime (((Finset.range (r + 1)).filter (fun k => 1 < k ∧ ¬ k.Prime)).lcm id))
    (hs : Even n → 2 ≤ r → r ≤ 3 → KPFactorStarSign F r n)
    (hp : ∀ k : ℤ, (k = 1 ∨ k = -1) → H = hilbertNormResiduePairing hζ ^ k →
      KPPrimeFactorUnit r hζ k ε) : KPUnitHeckeComparison r hn H ε := by
  by_cases hr : r ≤ 1
  · exact kpUnitHeckeComparison_of_le_one hn hζ H hH ε hr
  cases r with
  | zero => omega
  | succ r =>
    intro hA c hc ψ hψ κ σ D hD χt χ hε hχ
    have hskew (x y : Fˣ) : H⁻¹ x y * H⁻¹ y x = 1 := by
      simp only [MonoidHom.inv_apply, hilbertNormResiduePairing_skew hζ hH x y, inv_inv,
        inv_mul_cancel]
    have hκ (b d : Fin (r + 1) → Fˣ) : κ (diagonalUnits b, diagonalUnits d) = torusPairing H 0 b d :=
      steinbergKPCocycle_diagonal hc ψ n hn hA H 0 (fun i => hψ _) hskew b d
    have hσ (b d : Fin (r + 1) → Fˣ) : σ (diagonalUnits b, diagonalUnits d) = torusPairing H c b d := by
      dsimp only [σ]
      rw [CentralTwoCocycle.pointwiseMul_apply, hκ, determinantTwist_apply,
        determinant_diagonalUnits, determinant_diagonalUnits, torusPairing_apply,
        zpow_zero, mul_one, torusPairing_apply]
      rfl
    apply kpHeckeIntegralIdentity_unit_of_integralUnitFunctions (Nat.succ_pos r) hn hζ κ H c hA hH
      hσ D hD ε χ χt hε hχ
    apply kpIntegralUnitIdentity_of_noncoprimeCentralizers hn hnAbs hζ κ H hH c D hD.1 ε
    have hnp := degree_coprime_residueChar hnAbs
    obtain ⟨k, hk, hHk⟩ : ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ H = hilbertNormResiduePairing hζ ^ k := by
      rcases hH with h | h
      · exact ⟨1, Or.inl rfl, by simpa using h⟩
      · exact ⟨-1, Or.inr rfl, by simpa using h⟩
    apply kpIntegralNoncoprimeCentralizerIdentity_of_factorComparisons hn hnp hζ κ H c k D hD.1 ε
      (fun b d => (hσ b d).trans (by rw [hHk]))
    exact kpIntegralFactorAssembly hn hζ H c k ε hc' hnp hH (fun he => hs he (by omega))
      (hp k hk hHk)

/-- The unit orbital identity in all ranks for tame covering degree prime to the rank factorial. -/
def KPUnitHeckeFactorial (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (r n : ℕ) [NeZero n] : Prop :=
  n.Coprime r.factorial → residueNormalizedAbsoluteValue F (n : F) = 1 →
    ∀ (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
      (H : Fˣ →* Fˣ →* rootsOfUnity n F),
      (H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹) →
      ∀ ε : rootsOfUnity n F →* ℂˣ, KPUnitHeckeComparison r hn H ε

theorem kpUnitHeckeFactorial [CharZero F] : KPUnitHeckeFactorial F r n := by
  intro hcop hnAbs hn hζ H hH ε
  apply kpUnitHeckeComparison_of_primeFactors hn hζ H hH ε hnAbs
  · apply hcop.of_dvd_right
    apply Finset.lcm_dvd
    intro j hj
    obtain ⟨hj, hj', _⟩ := Finset.mem_filter.mp hj
    exact Nat.dvd_factorial (Nat.zero_lt_of_lt hj') (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  · intro he hr _
    exact False.elim (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) (even_iff_two_dvd.mp he)
      (Nat.dvd_factorial (by decide) hr) hcop)
  · intro k _ _ L _ _ _ _ _ _ _ _ _ d hd hdv hle
    exact False.elim (Nat.not_coprime_of_dvd_of_dvd hd.one_lt hdv
      (Nat.dvd_factorial hd.pos hle) hcop)

end Langlands.KazhdanPatterson
