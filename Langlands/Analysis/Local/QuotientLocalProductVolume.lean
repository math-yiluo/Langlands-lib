import Langlands.Analysis.Local.QuotientCompactOpenOrbitProof
import Langlands.Analysis.Local.QuotientNormalizingFunction

/-! # The volume of a product with a quotient section -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.QuotientIntegration

variable {G : Type*} [Group G]

/-- The image of a subgroup set times a set of coset representatives under multiplication. -/
def quotientLocalProduct (H : Subgroup G) (A : Set H) (S : Set G) : Set G :=
  (fun p : H × G => p.1.val * p.2) '' (A ×ˢ S)

private theorem mem_quotientLocalProduct_iff (H : Subgroup G) {A : Set H} {S : Set G}
    (hS : InjOn (leftQuotientMap H) S) {a : H} {s : G} (hs : s ∈ S) :
    a.val * s ∈ quotientLocalProduct H A S ↔ a ∈ A := by
  constructor
  · rintro ⟨⟨b, z⟩, ⟨hb, hz⟩, h⟩
    change b.val * z = a.val * s at h
    have hq : leftQuotientMap H z = leftQuotientMap H s := by
      simpa only [leftQuotientMap_subgroup_mul] using congrArg (leftQuotientMap H) h
    obtain rfl := hS hz hs hq
    obtain rfl : b = a := Subtype.ext (mul_right_cancel h)
    exact hb
  · exact fun ha => ⟨(a, s), ⟨ha, hs⟩, rfl⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (H : Subgroup G) [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
  (μG : Measure G) [IsFiniteMeasureOnCompacts μG]
  (μH : Measure H) [μH.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μH]
  (ν : Measure (LeftQuotient H))

/-- Weil's formula on a measurable product with an injective quotient section. -/
def QuotientLocalProductVolumeStatement
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (H : Subgroup G) [MeasurableSpace H] [BorelSpace H] [MeasurableSpace (LeftQuotient H)]
    [BorelSpace (LeftQuotient H)] (μG : Measure G) [IsFiniteMeasureOnCompacts μG] (μH : Measure H)
    [μH.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μH] (ν : Measure (LeftQuotient H)) : Prop :=
  IsClosed (H : Set G) → IsCompatible H μG μH ν →
  ∀ (A : Set H) (S : Set G), InjOn (leftQuotientMap H) S →
    MeasurableSet A → MeasurableSet (quotientLocalProduct H A S) →
    MeasurableSet (leftQuotientMap H '' S) →
    μG (quotientLocalProduct H A S) = μH A * ν (leftQuotientMap H '' S)

theorem quotientLocalProductVolume : QuotientLocalProductVolumeStatement H μG μH ν := by
  classical
  intro hH hν A S hS hA hB hQ
  let B := quotientLocalProduct H A S
  let Q := leftQuotientMap H '' S
  let f : G → ℝ≥0∞ := B.indicator fun _ => 1
  have hf : Measurable f := measurable_one.indicator hB
  have havg : quotientAverageENNReal H μH f = Q.indicator (fun _ => μH A) := by
    funext q
    by_cases hq : q ∈ Q
    · obtain ⟨s, hs, rfl⟩ := hq
      rw [indicator_of_mem (mem_image_of_mem _ hs)]
      change (∫⁻ a : H, f (a.val * s) ∂μH) = μH A
      rw [← lintegral_indicator_one hA]
      apply lintegral_congr
      intro a
      change (if a.val * s ∈ quotientLocalProduct H A S then (1 : ℝ≥0∞) else 0) =
        if a ∈ A then 1 else 0
      rw [mem_quotientLocalProduct_iff H hS hs]
    · rw [indicator_of_notMem hq]
      induction q using Quotient.inductionOn with
      | h g =>
        rw [quotientAverageENNReal_mk, ← lintegral_zero]
        apply lintegral_congr
        intro a
        have hn : a.val * g ∉ B := by
          rintro ⟨⟨b, z⟩, ⟨_, hz⟩, h⟩
          change b.val * z = a.val * g at h
          apply hq
          refine ⟨z, hz, ?_⟩
          change leftQuotientMap H z = leftQuotientMap H g
          simpa only [leftQuotientMap_subgroup_mul] using congrArg (leftQuotientMap H) h
        exact indicator_of_notMem hn _
  change μG B = μH A * ν Q
  calc
    μG B = ∫⁻ g, f g ∂μG := (lintegral_indicator_one hB).symm
    _ = ∫⁻ q, quotientAverageENNReal H μH f q ∂ν :=
      hν.lintegral_eq_lintegral_quotientAverageENNReal hH f hf
    _ = μH A * ν Q := by rw [havg, lintegral_indicator hQ, setLIntegral_const]

/-- The real mass of a quotient section is obtained by dividing the product mass
by the subgroup mass. -/
theorem measureReal_quotientLocalProduct_eq_div (hH : IsClosed (H : Set G))
    (hν : IsCompatible H μG μH ν) {A : Set H} {S : Set G}
    (hS : InjOn (leftQuotientMap H) S) (hA : MeasurableSet A)
    (hB : MeasurableSet (quotientLocalProduct H A S))
    (hQ : MeasurableSet (leftQuotientMap H '' S)) (hpos : μH.real A ≠ 0) :
    ν.real (leftQuotientMap H '' S) = μG.real (quotientLocalProduct H A S) / μH.real A := by
  have h := congrArg ENNReal.toReal (quotientLocalProductVolume H μG μH ν hH hν A S hS hA hB hQ)
  rw [ENNReal.toReal_mul] at h
  exact (eq_div_iff hpos).mpr ((mul_comm _ _).trans h.symm)

end Langlands.QuotientIntegration
