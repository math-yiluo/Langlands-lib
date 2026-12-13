import Langlands.BaseChange.SemisimpleCentralizerHaar
import Langlands.Covering.KazhdanPatterson.KPCoprimePowerStarSign
import Langlands.Covering.KazhdanPatterson.KPIntegralCentralizerDescent
import Langlands.Covering.KazhdanPatterson.KPUnitHeckeIntegralsFromIntegral
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.OppositeUnipotentDisplacement

/-! # Reduction of the integral unit comparison to noncoprime finite order -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter ValuativeRel CharZeroLocalField Conductor LocalField KTheory
open GeneralLinearGroup (integralSubgroup)
open NormalizedTwoCocycle.Extension (projection)
open scoped _root_.Topology

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ}

local notation "G" => GeneralLinear (r + 1) F
local notation "O" => Valuation.integer (ValuativeRel.valuation F)
local notation "K" => integralSubgroup (Fin (r + 1)) (FML.ringOfIntegers F)

/-- Coprimality with the residue characteristic and the finite-order Jordan part
provides a sequence of coprime powers of `g` converging to the identity. -/
theorem IsTopologicalJordanDecomposition.hasCoprimePowersTendingToOne
    {g s u : G} (h : IsTopologicalJordanDecomposition (residueChar F) g s u)
    (hp : n.Coprime (residueChar F)) (hs : n.Coprime (orderOf s)) :
    HasCoprimePowersTendingToOne n g := by
  let p := residueChar F
  let m := orderOf s
  obtain ⟨b, hb, -, hsb⟩ := h.2.2.1
  have hm : 0 < m := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨b, hb, hsb⟩)
  refine ⟨m * p, Nat.mul_pos hm (residueChar_prime F).pos, hs.mul_right hp, ?_⟩
  rw [tendsto_def]
  intro U hU
  obtain ⟨k, -, hk⟩ := principalLevelCofinal F r U hU
  let J := principalLevelOpenSubgroup F r k
  have hJ : ∀ᶠ j : ℕ in atTop, u ^ (p ^ j) ∈ J := h.2.2.2.eventually
    (J.isOpen.mem_nhds J.one_mem)
  filter_upwards [hJ, eventually_ge_atTop (1 : ℕ)] with j hj hjpos
  have hdiv : m ∣ (m * p) ^ j := dvd_trans (dvd_mul_right m p) (dvd_pow_self _ (by omega))
  obtain ⟨e, he⟩ := hdiv
  have hsm : s ^ ((m * p) ^ j) = 1 := by rw [he, pow_mul, pow_orderOf_eq_one, one_pow]
  have heq : g ^ ((m * p) ^ j) = (u ^ (p ^ j)) ^ (m ^ j) := by
    rw [h.1, h.2.1.mul_pow, hsm, one_mul, mul_pow, ← pow_mul, Nat.mul_comm (m ^ j)]
  apply hk
  change g ^ ((m * p) ^ j) ∈ J
  rw [heq]
  exact J.pow_mem hj _

private theorem coprime_residueChar_of_abs_eq_one
    (hnAbs : residueNormalizedAbsoluteValue F (n : F) = 1) : n.Coprime (residueChar F) := by
  have hge := vle_of_residueNormalizedAbsoluteValue_le F (x := (1 : F)) (y := (n : F))
    (by rw [hnAbs, map_one])
  have hnV : valuation F (n : F) = 1 := le_antisymm (valuation_natCast_le_one F n) (by
    simpa only [map_one] using
      (Valuation.Compatible.vle_iff_le (v := valuation F) (1 : F) (n : F)).1 hge)
  have hunit : IsUnit (n : O) :=
    (Valuation.Integers.isUnit_iff_valuation_eq_one (Valuation.integer.integers (valuation F))).mpr
      (by simpa using hnV)
  have hres := (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hunit
  rw [map_natCast] at hres
  exact ((residueChar_prime F).coprime_iff_not_dvd.mpr
    (fun h => hres ((ringChar.spec (IsLocalRing.ResidueField O) n).2 h))).symm

/-- The comparisons on finite-order centralizers that remain when the order of the
finite-order part shares a prime factor with the covering degree. -/
def KPIntegralNoncoprimeCentralizerIdentity
    (hn : (n : F) ≠ 0) (κ : CentralTwoCocycle G (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c))))
    (ε : rootsOfUnity n F →* ℂˣ) : Prop :=
  ∀ g ∈ K, ∀ s u : G, IsTopologicalJordanDecomposition (residueChar F) g s u →
    ¬ n.Coprime (orderOf s) → JacquetLanglands.IsRegularSemisimple (g ^ n) →
      KPIntegralCentralizerIdentity hn κ H c D ε g s

/-- The ambient integral unit identity follows from the relative comparison in the
noncoprime case. The coprime case uses the tame Weyl factor and star sign identities. -/
theorem kpIntegralUnitIdentity_of_noncoprimeCentralizers [CharZero F] [NeZero n]
    (hn : (n : F) ≠ 0) (hnAbs : residueNormalizedAbsoluteValue F (n : F) = 1)
    (hζ : (primitiveRoots n F).Nonempty) (κ : CentralTwoCocycle G (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹) (c : ℤ)
    (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c))))
    (hD : D.base.toSubgroup = K) (ε : rootsOfUnity n F →* ℂˣ)
    (hlocal : KPIntegralNoncoprimeCentralizerIdentity hn κ H c D ε) :
    KPIntegralUnitIdentity hn κ H c D ε := by
  intro g hg hreg
  obtain ⟨s, -, u, -, h⟩ := exists_integral_topologicalJordanDecomposition g hg
  by_cases hs : n.Coprime (orderOf s)
  · have hlim := h.hasCoprimePowersTendingToOne (coprime_residueChar_of_abs_eq_one hnAbs) hs
    rcases Nat.even_or_odd n with he | ho
    · exact kpHeckeIntegralIdentity_integralUnit_of_tendsto_coprime_of_even
        hn hnAbs he hζ κ H hH c D hD ε g hlim hreg
    · exact kpHeckeIntegralIdentity_integralUnit_of_tendsto_coprime_of_odd
        hn hnAbs ho κ H c D hD ε g hlim hreg
  · obtain ⟨m, hm, -, hsm⟩ := h.2.2.1
    have hpow : (s ^ n) ^ m = 1 := by rw [pow_right_comm, hsm, one_pow]
    have hHaar := BaseChange.exists_twoSidedHaar_glCentralizer_of_pow_eq_one (s ^ n)
      (Nat.cast_ne_zero.mpr hm.ne') hpow
    exact kpHeckeIntegralIdentity_integralUnit_of_centralizer hn κ H c D ε hD hg h hreg hHaar
      (hlocal g hg s u h hs hreg)

end Langlands.KazhdanPatterson
