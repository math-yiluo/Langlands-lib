import Langlands.Representation.Shahidi.CoefficientRankPadding
import Langlands.Representation.Shahidi.ScaledCoefficientProduct

/-! # Determining the comparison scalar by simultaneous character padding -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory Parabolic RankinSelberg Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier

variable {a : ℕ}
  (A : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + 1) F.Carrier))
  (ψ : UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

set_option hygiene false in
local notation "Rep[" i "]" => SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (i + 1) F.Carrier)

/-- A common scalar for all generic second blocks of the specified rank. -/
def UniformLeviComparisonScalar (b : ℕ) (t : ℂ) : Prop :=
  ∀ B : Rep[b], IsGeneric ψ b B.representation → ∀ ω : F.Carrierˣ →* ℂˣ,
    Classification.HasGLCentralCharacter F.Carrier (b + 1) B.representation ω →
    HasLeviComparisonScalar F ψ ν A.representation B.representation ω t

/-- A rank-one factor with the prescribed comparison scalar can be chosen
in generic position relative to any single generic second block. -/
def HasLeviPaddingScalar (t : ℂ) : Prop :=
  ∀ {b : ℕ} (B : Rep[b]), IsGeneric ψ b B.representation →
    ∃ (C : Rep[0]) (ω : F.Carrierˣ →* ℂˣ), IsGeneric ψ 0 C.representation ∧
      Classification.HasGLCentralCharacter F.Carrier 1 C.representation ω ∧
      IsGeneric ψ (b + 1) (twoBlockProductSmoothRep F (m := b) (n := 0) B C).representation ∧
      HasLeviComparisonScalar F ψ ν A.representation C.representation ω t

set_option maxHeartbeats 1300000 in
private def rankOnePaddingProductEquiv {b : ℕ}
    (B : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (b + 1) F.Carrier))
    (C : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear 1 F.Carrier)) :
    (twoBlockProductSmoothRep F (m := b) (n := 0) B C).representation.Equiv
      (HighlyRamified.pairInduced F B C) := by
  let D := twoBlockShape b 0
  let m := HighlyRamified.pairSizes b
  have hs (i : Fin 2) : D.size i = m i + 1 := by
    fin_cases i <;> rfl
  let π (i : Fin 2) : Representation ℂ (GeneralLinear (D.size i) F.Carrier)
      (pairCarrier B C i) :=
    pairFamily B.representation C.representation i
  let ρ (i : Fin 2) := (HighlyRamified.pairFamily F B C i).representation
  have e (i : Fin 2) : (hs i ▸ π i).Equiv (ρ i) := by
    refine Fin.cases (motive := fun j => (hs j ▸ π j).Equiv (ρ j)) ?_ ?_ i
    · exact Representation.Equiv.refl B.representation
    · intro j
      refine Fin.cases (motive := fun k => (hs k.succ ▸ π k.succ).Equiv (ρ k.succ)) ?_
        finZeroElim j
      exact Representation.Equiv.refl C.representation
  exact RankinSelberg.Padic.normalizedProductInducedEquiv_of_sizes F D m hs
    (HighlyRamified.pairSizes_sum b) π ρ e


variable (hψ : F.canonicalTopologicalData.additiveConductor ψ = 0)
  (hA : IsGeneric ψ a A.representation)

include hψ hA

set_option maxHeartbeats 3200000 in
/-- Use one auxiliary block for which the exact comparison holds. Excluding two
finite sets ensures that the same character can pad both that block and `B`. -/
theorem hasLeviPaddingScalar_of_predecessor {d : ℕ} {t : ℂ}
    (hU : UniformLeviComparisonScalar F A ψ ν (d + 1) t)
    (S : Rep[d]) (hS : IsGeneric ψ d S.representation) (ωS : F.Carrierˣ →* ℂˣ)
    (hωS : Classification.HasGLCentralCharacter F.Carrier (d + 1) S.representation ωS)
    (he : IsRectangularLeviGammaComparison F ψ ν ν.val A.representation S.representation ωS) :
    HasLeviPaddingScalar F A ψ ν t := by
  intro b B hB
  let _ : Infinite ℂˣ := HighlyRamified.infinite_units_complex
  obtain ⟨z, hz⟩ := ((HighlyRamified.pairInductionGenericity.{uF, max uF uV} p F ψ d S hS).union
    (HighlyRamified.pairInductionGenericity.{uF, max uF uV} p F ψ b B hB)).exists_notMem
  let C := HighlyRamified.unramifiedRankOne.{uF, max uF uV} F z
  let ωC := unramifiedPaddingCharacter F z
  have hC := HighlyRamified.isGeneric_unramifiedRankOne.{uF, max uF uV} F ψ z
  have hωC := HighlyRamified.hasScalarCharacter_unramifiedRankOne.{uF, max uF uV} F z
  have hSC : IsGeneric ψ (d + 1) (twoBlockProductSmoothRep F (m := d) (n := 0) S C).representation :=
    (isGeneric_iff_of_equiv ψ (d + 1) (rankOnePaddingProductEquiv F S C)).2
      (not_not.mp (fun h => hz (Or.inl h)))
  have hBC : IsGeneric ψ (b + 1) (twoBlockProductSmoothRep F (m := b) (n := 0) B C).representation :=
    (isGeneric_iff_of_equiv ψ (b + 1) (rankOnePaddingProductEquiv F B C)).2
      (not_not.mp (fun h => hz (Or.inr h)))
  refine ⟨C, ωC, hC, hωC, hBC, ?_⟩
  exact leviComparisonScalar_of_product_left.{uF, uV} F A S C ψ ν hψ hA hS hC hSC ωS ωC he
    (hU _ hSC _ (hasGLCentralCharacter_twoBlockProduct.{uF, uV} F S C hωS hωC))

set_option maxHeartbeats 3000000 in
private theorem exists_product_power {t : ℂ} (hpad : HasLeviPaddingScalar F A ψ ν t) (b : ℕ) :
    ∃ (B : Rep[b]) (ω : F.Carrierˣ →* ℂˣ), IsGeneric ψ b B.representation ∧
      Classification.HasGLCentralCharacter F.Carrier (b + 1) B.representation ω ∧
      HasLeviComparisonScalar F ψ ν A.representation B.representation ω (t ^ (b + 1)) := by
  induction b with
  | zero =>
    obtain ⟨C, ωC, hC, hωC, _, hc⟩ := hpad A hA
    exact ⟨C, ωC, hC, hωC, by simpa only [Nat.zero_add, pow_one] using hc⟩
  | succ b ih =>
    obtain ⟨B, ωB, hB, hωB, hb⟩ := ih
    obtain ⟨C, ωC, hC, hωC, hBC, hc⟩ := hpad B hB
    refine ⟨twoBlockProductSmoothRep F (m := b) (n := 0) B C, ωB * ωC, hBC,
      hasGLCentralCharacter_twoBlockProduct.{uF, uV} F B C hωB hωC, ?_⟩
    rw [pow_succ]
    exact leviComparisonScalar_product.{uF, uV} F A B C ψ ν hψ hA hB hC hBC ωB ωC hb hc

/-- The positive common scalar in rank at least two must be one: a generic
product of characters gives its rank-th power at the same rank. -/
theorem uniformLeviComparisonScalar_eq_one {d : ℕ} {t : ℝ} (ht : 0 < t)
    (hU : UniformLeviComparisonScalar F A ψ ν (d + 1) (t : ℂ))
    (hpad : HasLeviPaddingScalar F A ψ ν (t : ℂ)) : t = 1 := by
  obtain ⟨B, ω, hB, hω, hb⟩ := exists_product_power F A ψ ν hψ hA hpad (d + 1)
  have hp := leviComparisonScalar_unique F ψ ν ω hA hB hb (hU B hB ω hω)
  have he : t ^ (d + 1 + 1) = t := by exact_mod_cast hp
  rw [pow_succ] at he
  exact (pow_eq_one_iff_of_nonneg ht.le (Nat.succ_ne_zero d)).mp
    (mul_right_cancel₀ ht.ne' (he.trans (one_mul t).symm))

set_option maxHeartbeats 3800000 in
/-- With one exactly normalized predecessor, the comparison holds for every
second block at or below the common rank. -/
theorem rectangularComparison_of_uniformScalar_predecessor {d : ℕ} {t : ℝ} (ht : 0 < t)
    (hU : UniformLeviComparisonScalar F A ψ ν (d + 1) (t : ℂ))
    (S : Rep[d]) (hS : IsGeneric ψ d S.representation) (ωS : F.Carrierˣ →* ℂˣ)
    (hωS : Classification.HasGLCentralCharacter F.Carrier (d + 1) S.representation ωS)
    (he : IsRectangularLeviGammaComparison F ψ ν ν.val A.representation S.representation ωS) :
    ∀ b ≤ d + 1, RectangularLeviGammaComparisonAgainst F A ψ ν ν.val b := by
  have hp : HasLeviPaddingScalar F A ψ ν (t : ℂ) := hasLeviPaddingScalar_of_predecessor F A ψ ν hψ hA hU S hS ωS hωS he
  have ht1 := uniformLeviComparisonScalar_eq_one F A ψ ν hψ hA ht hU hp
  rw [ht1, Complex.ofReal_one] at hU hp
  have h (k : ℕ) : ∀ b, b + k = d + 1 → RectangularLeviGammaComparisonAgainst F A ψ ν ν.val b := by
    induction k with
    | zero =>
      intro b hb
      rw [Nat.add_zero] at hb
      subst b
      intro B hB ω hω
      exact (hasLeviComparisonScalar_one F ψ ν _ _ _).mp (hU B hB ω hω)
    | succ k ih =>
      intro b hb B hB ωB hωB
      obtain ⟨C, ωC, hC, hωC, hBC, hc⟩ := hp B hB
      exact (rectangularLeviGammaComparison_product_iff.{uF, uV} F A B C ψ ν ν.val hψ hA hB hC hBC
        ωB ωC ((hasLeviComparisonScalar_one F ψ ν _ _ _).mp hc)).mp
        (ih (b + 1) (by omega) _ hBC _ (hasGLCentralCharacter_twoBlockProduct.{uF, uV} F B C hωB hωC))
  intro b hb
  exact h (d + 1 - b) b (by omega)

end Langlands.Shahidi
