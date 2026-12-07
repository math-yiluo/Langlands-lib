import Langlands.Representation.Archimedean.RealLanglandsConstituentDominanceProof

/-! # Equality of real position exponents for two standard quotients -/

noncomputable section

open Finset
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.RealLanglandsDominance

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.LocalFactor.Archimedean RealInducedStandardBound RealLeviChart RealLeviSlices RealTieClasses
  RealLeviDuality

universe uV

variable {n : ℕ} {ds es : List RealBlock}
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℝ) V}
  {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V}
  {A : StdSpace n ds →ₗ[ℂ] V} {B : StdSpace n es →ₗ[ℂ] V}

/-- Weak dominance applies to quotients by taking the top stable subspace. -/
theorem prefix_le_of_common_quotient
    (hds : realRank ds = n) (hes : realRank es = n)
    (hordD : IsRealLanglandsOrdered ds) (hordE : IsRealLanglandsOrdered es)
    (hirr : IsIrreducibleGKModule ρ π)
    (hA0 : A ≠ 0) (hA : IsRealStandardIntertwiner n ρ π ds A)
    (hB0 : B ≠ 0) (hB : IsRealStandardIntertwiner n ρ π es B) :
    ∀ k ≤ n, ∑ l ∈ range k, realPositionBlockExponent es l ≤
      ∑ l ∈ range k, realPositionBlockExponent ds l := by
  let W : Submodule ℂ (StdSpace n ds) := ⊤
  have hW : IsGKSubmodule (realStandardRep n ds) (realStandardLie n ds) W :=
    ⟨fun _ _ _ => Submodule.mem_top, fun _ _ _ => Submodule.mem_top⟩
  let q := A ∘ₗ W.subtype
  have hq : IsGKSubquotientMap ρ π hW q := by
    refine ⟨?_, fun k w => hA.map_realStandardRep k w, fun Y w => hA.map_realStandardLie Y w⟩
    intro v
    obtain ⟨x, hx⟩ := hA.surjective hirr hA0 v
    exact ⟨⟨x, Submodule.mem_top⟩, hx⟩
  have htot := sum_blockExponent_eq hds hes hirr hW hq hB0 hB
  have hantiD : ∀ p q : ℕ, p ≤ q → q < n →
      realPositionBlockExponent ds q ≤ realPositionBlockExponent ds p :=
    fun p q hpq hq => realPositionBlockExponent_anti ds hordD p q hpq (by rw [hds]; exact hq)
  have hantiE : ∀ p q : ℕ, p ≤ q → q < n →
      realPositionBlockExponent es q ≤ realPositionBlockExponent es p :=
    fun p q hpq hq => realPositionBlockExponent_anti es hordE p q hpq (by rw [hes]; exact hq)
  obtain ⟨c, dss, hflat, _, heq, hlt⟩ := exists_tieClasses es hordE
  have hN : ∑ i, sz dss i = n := by rw [← realRank_flat, hflat, hes]
  refine prefix_le_of_boundaries hantiE hantiD htot fun k hk0 hk hdrop => ?_
  rw [← hflat] at hdrop
  obtain ⟨j, rfl⟩ := exists_start_eq_of_drop heq hk0 (by rw [hN]; exact hk) hdrop
  exact prefix_sum_le_at_start hN htot
    (tail_sum_le hN hflat heq hlt hds hantiD hirr hW hq hB0 hB j.2)

/-- Two ordered standard modules with a common irreducible quotient have the same real
block exponent at each position. -/
theorem positionExponent_eq_of_common_quotient
    (hds : realRank ds = n) (hes : realRank es = n)
    (hordD : IsRealLanglandsOrdered ds) (hordE : IsRealLanglandsOrdered es)
    (hirr : IsIrreducibleGKModule ρ π)
    (hA0 : A ≠ 0) (hA : IsRealStandardIntertwiner n ρ π ds A)
    (hB0 : B ≠ 0) (hB : IsRealStandardIntertwiner n ρ π es B) :
    ∀ l < n, realPositionBlockExponent ds l = realPositionBlockExponent es l := by
  have hD := prefix_le_of_common_quotient hds hes hordD hordE hirr hA0 hA hB0 hB
  have hE := prefix_le_of_common_quotient hes hds hordE hordD hirr hB0 hB hA0 hA
  have hprefix : ∀ k ≤ n, ∑ l ∈ range k, realPositionBlockExponent ds l =
      ∑ l ∈ range k, realPositionBlockExponent es l :=
    fun k hk => le_antisymm (hE k hk) (hD k hk)
  intro l hl
  have h := hprefix (l + 1) hl
  simpa only [sum_range_succ, hprefix l hl.le, add_right_inj] using h

end Langlands.Archimedean.RealLanglandsDominance
