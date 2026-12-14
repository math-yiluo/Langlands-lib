import Langlands.Covering.KazhdanPatterson.KPSmallFactorStarSign
import Langlands.Covering.KazhdanPatterson.KPQuadraticShiftSign
import Langlands.Covering.KazhdanPatterson.KPCubicShiftSign

/-! # The unit orbital identity in the composite-coprime range -/

noncomputable section

namespace Langlands.KazhdanPatterson

open KTheory ValuativeRel CharZeroLocalField LocalField
open private degree_coprime_residueChar from Langlands.Covering.KazhdanPatterson.KPUnitHeckeFactorial
open private valuation_two_eq_one_of_even from Langlands.Covering.KazhdanPatterson.KPCoprimePowerStarSign

/-- The unit identity of Kazhdan–Patterson (1986), Corollary 5.4, with the
coefficient and central characters as in `KPUnitHeckeComparison`. -/
def KPUnitHeckeComposite (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (r n : ℕ) [NeZero n] : Prop :=
  n.Coprime (((Finset.range (r + 1)).filter (fun k => 1 < k ∧ ¬ k.Prime)).lcm id) →
  residueNormalizedAbsoluteValue F (n : F) = 1 →
  ∀ (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹) →
    ∀ ε : rootsOfUnity n F →* ℂˣ, Function.Injective ε → KPUnitHeckeComparison r hn H ε

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ} [NeZero n]

omit [NeZero n] [CharZero F] in
private theorem unit_two_of_even (he : Even n) (hp : n.Coprime (residueChar F)) :
    valuation F (2 : F) = 1 :=
  valuation_two_eq_one_of_even he (valuation_natCast_eq_one F
    ((residueChar_prime F).coprime_iff_not_dvd.mp hp.symm))

theorem kpUnitHeckeComposite : KPUnitHeckeComposite F r n := by
  intro hc ha hn hζ H hH ε hε
  apply kpUnitHeckeComparison_of_smallSigns hn hζ H hH ε hε ha hc
  · intro he hlow hhigh
    have hp := degree_coprime_residueChar ha
    cases r with
    | zero => omega
    | succ r => exact kpSmallFactorStarSign hhigh he hp (unit_two_of_even he hp)
  · intro he L _ _ _ _ _ hp hζL d hd hle _
    have h₂ := unit_two_of_even he hp
    have := hd.two_le
    have hd' : d = 2 ∨ d = 3 := by omega
    rcases hd' with rfl | rfl
    · exact kpSmallPrimeShiftSign_two he hζL h₂
    · exact kpSmallPrimeShiftSign_three h₂

end Langlands.KazhdanPatterson
