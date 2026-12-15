import Langlands.Covering.KazhdanPatterson.KPMatchedLiftTrace
import Langlands.Covering.KazhdanPatterson.KPUnitHeckeFactorial

/-! # Tame orbital matching for the compact unit tests -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa KTheory ValuativeRel CharZeroLocalField LocalField
open GeneralLinearGroup (integralSubgroup exists_conj_mem_integralSubgroup_of_pow)
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)
open Langlands.TraceFormula (orbitalIntegral twistedOrbitalIntegral twistedOrbitFunction
  twistedOrbitFunction_mk)
open _root_.MeasureTheory
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} [NeZero n]

set_option hygiene false in
local notation "G" => GeneralLinear (r + 1) F
set_option hygiene false in
local notation "O" => FML.ringOfIntegers F
set_option hygiene false in
local notation "K" => integralSubgroup (Fin (r + 1)) O

variable (hn : (n : F) ≠ 0) (κ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
set_option hygiene false in
local notation "σ" => κ.pointwiseMul (determinantTwist H c)
variable (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c)))) (ε : rootsOfUnity n F →* ℂˣ)

/-- The compact unit match on all classes with regular power. -/
def KPTameUnitMatch : Prop :=
  KPStarOrbitalMatch hn κ H c kpIntegralUnitFunction (kpCoveredIntegralUnitFunction σ D ε)

variable [CharZero F]

omit [CharZero F] in
/-- Either a conjugate is integral, or both compact unit orbital integrals vanish. -/
theorem kpTameUnitMatch_of_integral (hD : D.base.toSubgroup = K)
    (h : KPIntegralUnitIdentity hn κ H c D ε) : KPTameUnitMatch hn κ H c D ε := by
  intro ξ hξ
  by_cases hx : ∃ x : G, x⁻¹ * ξ * x ∈ K
  · obtain ⟨x, hx⟩ := hx
    apply kpHeckeIntegralIdentity_of_conj hn κ H c x ξ
    apply h _ hx
    rw [show (x⁻¹ * ξ * x) ^ n = x⁻¹ * ξ ^ n * x by
      simpa only [inv_inv] using (conj_pow (a := x⁻¹) (b := ξ) (i := n))]
    exact BaseChange.isRegularSemisimple_conj hξ _
  intro ν _ _
  have hbase (x : G) : kpIntegralUnitFunction (x⁻¹ * ξ * x) = 0 := by
    rw [kpIntegralUnitFunction, ite_eq_right (fun hx' => hx ⟨x, hx'⟩)]
  have hcover (x : G) : kpCoveredIntegralUnitFunction σ D ε
      ((sectionMap σ x)⁻¹ * kpTwistedStarMap hn κ H c ξ * sectionMap σ x) = 0 := by
    unfold kpCoveredIntegralUnitFunction
    apply dite_eq_right
    intro hx'
    rw [map_mul, map_mul, map_inv, projection_sectionMap, projection_kpTwistedStarMap] at hx'
    have hp : (x⁻¹ * ξ * x) ^ n ∈ K := by
      rw [show (x⁻¹ * ξ * x) ^ n = x⁻¹ * ξ ^ n * x by
        simpa only [inv_inv] using (conj_pow (a := x⁻¹) (b := ξ) (i := n)), ← hD]
      exact hx'
    obtain ⟨y, hy⟩ := exists_conj_mem_integralSubgroup_of_pow O _ (NeZero.pos n) hp
    apply hx
    exact ⟨x * y, by simpa only [_root_.mul_inv_rev, mul_assoc] using hy⟩
  have ho : orbitalIntegral ξ ν kpIntegralUnitFunction = 0 := by
    have hf : twistedOrbitFunction (MonoidHom.id G) ξ kpIntegralUnitFunction = 0 := by
      funext q
      refine Quotient.inductionOn q fun x => ?_
      simpa only [twistedOrbitFunction_mk, MonoidHom.id_apply, Pi.zero_apply] using hbase x
    simp only [orbitalIntegral, twistedOrbitalIntegral, hf, Pi.zero_apply, integral_zero]
  rw [ho, coverOrbitalIntegral]
  simp only [hcover, integral_zero, mul_zero]

/-- Under the first Mezo assumption the exceptional prime factors in the
integral Jordan comparison cannot occur. Only the diagonal cocycle formula
and the base of the splitting enter the comparison. -/
theorem kpTameUnitMatch (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r + 1) c)
    (hnAbs : residueNormalizedAbsoluteValue F (n : F) = 1)
    (hζ : (primitiveRoots n F).Nonempty)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hσ : ∀ t u : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hD : D.base.toSubgroup = K) : KPTameUnitMatch hn κ H c D ε := by
  apply kpTameUnitMatch_of_integral hn κ H c D ε hD
  apply kpIntegralUnitIdentity_of_noncoprimeCentralizers hn hnAbs hζ κ H hH c D hD ε
  have hnp : n.Coprime (residueChar F) := by
    have hv := (Valuation.Compatible.vle_iff_le (v := valuation F) (1 : F) (n : F)).mp
      (vle_of_residueNormalizedAbsoluteValue_le F (by rw [hnAbs, map_one]))
    rw [map_one] at hv
    apply Nat.Coprime.symm
    apply (residueChar_prime F).coprime_iff_not_dvd.mpr
    rintro ⟨a, ha⟩
    rw [ha, Nat.cast_mul, map_mul] at hv
    exact (valuation_residueChar_lt_one F).not_ge (hv.trans (mul_le_of_le_one_right zero_le
      (valuation_natCast_le_one F a)))
  obtain ⟨k, hHk⟩ : ∃ k : ℤ, H = hilbertNormResiduePairing hζ ^ k := by
    rcases hH with h | h
    · exact ⟨1, by simpa using h⟩
    · exact ⟨-1, by simpa using h⟩
  apply kpIntegralNoncoprimeCentralizerIdentity_of_factorComparisons hn hnp hζ κ H c k D hD ε
    (fun b d => (hσ b d).trans (by rw [hHk]))
  refine kpIntegralFactorAssembly hn hζ H c k ε ?_ hnp hH ?_ ?_
  · refine Nat.Coprime.of_dvd_right (Finset.lcm_dvd_prod _ _) ?_
    apply Nat.coprime_prod_right_iff.mpr
    intro j hj
    obtain ⟨hj, hj', _⟩ := Finset.mem_filter.mp hj
    exact (h1 j hj' (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).1
  · intro he
    exact False.elim (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) (even_iff_two_dvd.mp he)
      (dvd_refl 2) (h1 2 (by decide) (by omega)).1)
  · intro L _ _ _ _ _ _ _ _ _ d hd hdv hle
    exact False.elim (Nat.not_coprime_of_dvd_of_dvd hd.one_lt hdv (dvd_refl d) (h1 d hd.one_lt hle).1)

/-- The compact unit match for the Steinberg cover with determinant twist. -/
theorem kpTameUnitMatch_steinberg (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r + 1) c)
    (hnAbs : residueNormalizedAbsoluteValue F (n : F) = 1)
    (hζ : (primitiveRoots n F).Nonempty)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hc : (typeASteinbergProjection (r + 1) F).ker ≤ Subgroup.center (TypeASteinbergGroup (r + 1) F))
    (ψ : (typeASteinbergProjection (r + 1) F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) :
    let κ₀ := steinbergKPCocycle hc ψ n hn hA H 0
    ∀ D₀ : LocalSplitData (projection (κ₀.pointwiseMul (determinantTwist H c))),
      D₀.base.toSubgroup = K → KPTameUnitMatch hn κ₀ H c D₀ ε := by
  intro κ₀ D₀ hD
  refine kpTameUnitMatch hn κ₀ H c D₀ ε hr h1 hnAbs hζ hH ?_ hD
  intro b d
  have hskew (x y : Fˣ) : H⁻¹ x y * H⁻¹ y x = 1 := by
    simp only [MonoidHom.inv_apply, hilbertNormResiduePairing_skew hζ hH x y, inv_inv,
      inv_mul_cancel]
  have hκ : κ₀ (diagonalUnits b, diagonalUnits d) = torusPairing H 0 b d :=
    steinbergKPCocycle_diagonal hc ψ n hn hA H 0 (fun i => hψ _) hskew b d
  rw [CentralTwoCocycle.pointwiseMul_apply, hκ, determinantTwist_apply,
    determinant_diagonalUnits, determinant_diagonalUnits, torusPairing_apply,
    zpow_zero, mul_one, torusPairing_apply]
  rfl

end Langlands.KazhdanPatterson
