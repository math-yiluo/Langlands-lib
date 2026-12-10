import Langlands.Covering.KazhdanPatterson.KPFinitePowerTail
import Langlands.GaloisCohomology.Field.KummerSequence

/-! # Power tails outside the valuation unit ball -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa (IsUniformizingElement)
open Langlands.GaloisCohomology (UnitsModPow unitsPow)
open ValuativeRel
open Conductor.UnramifiedPrincipalSeries (ord ord_mul)

universe u

theorem units_mem_powerClassSet_iff {F : Type u} [Field F] {n : ℕ} (a ξ : Fˣ) :
    (a : F) ∈ powerClassSet n ξ ↔ (a : UnitsModPow F n) = ξ := by
  rw [QuotientGroup.eq_iff_div_mem]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    change b ^ n = a / ξ
    rw [← Units.ext hb, mul_comm ξ, mul_div_cancel_right]
  · intro h
    obtain ⟨b, hb⟩ := h
    have ha : a = b ^ n * ξ := div_eq_iff_eq_mul.mp hb.symm
    exact ⟨b, congrArg Units.val (by simpa only [mul_comm ξ] using ha.symm)⟩

variable {F : Type u} [Field F] [ValuativeRel F] {ϖ : Fˣ}
  (hϖ : IsUniformizingElement (valuation F) ϖ)

/-- Every power class has a representative whose finite power tail is the class
outside the valuation unit ball. -/
def KPFiniteUnitBallTailStatement : Prop :=
  ∀ (n : ℕ), n ≠ 0 → ∀ ξ : Fˣ,
    ∃ b : Fˣ, kpFinitePowerTail hϖ n (ξ * b ^ n) =
      (uniformizerBall ϖ 0)ᶜ ∩ powerClassSet n (ξ * b ^ n)

theorem kpFiniteUnitBallTail : KPFiniteUnitBallTailStatement hϖ := by
  intro n hn ξ
  let a : ℤ := -(n : ℤ)
  let b := ϖ ^ shellExponent hϖ n a ξ
  have hr : ξ * b ^ n = shellRep hϖ n a ξ := by
    rw [shellRep, mul_comm]
  obtain ⟨hl, hh⟩ := ord_shellRep_mem hϖ hn a ξ
  refine ⟨b, ?_⟩
  rw [hr]
  generalize he : shellRep hϖ n a ξ = η at hl hh ⊢
  change -(n : ℤ) ≤ ord hϖ η at hl
  have hη : ord hϖ η < 0 := by simpa [a] using hh
  ext t
  by_cases ht : t ∈ powerClassSet n η
  · obtain ⟨y, rfl⟩ := ht
    have hm : ((η * y ^ n : Fˣ) : F) ∈ powerClassSet n η := ⟨y, rfl⟩
    simp only [kpFinitePowerTail, Set.mem_inter_iff, Set.mem_compl_iff, hm, and_true,
      units_mem_uniformizerBall_iff hϖ, ord_mul, ord_pow_nat]
    constructor
    · omega
    · intro h
      have hy : ord hϖ y ≤ 0 := by
        by_contra! hpos
        have hprod := mul_le_mul_of_nonneg_left (show 1 ≤ ord hϖ y by omega)
          (Int.natCast_nonneg n)
        rw [mul_one] at hprod
        omega
      have hprod := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) hy
      omega
  · simp [kpFinitePowerTail, ht]

end Langlands.KazhdanPatterson
