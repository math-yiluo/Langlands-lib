import Langlands.Endoscopy.Weighted.RegularSupport
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! # Component divisors for strongly regular matching classes -/

namespace Langlands.Endoscopy.Weighted

universe u v w

/-- Restriction to the Levi preserves the full centralizer and the
component divisor at every representative, hence also the transfer sum. -/
def RegularCentralizerStatement : Prop :=
  ∀ {G : Type u} {X : Type v} {R : Type w} [Group G] [Fintype R]
    (B : TwistedSpace G X) (A M : Subgroup G) (δ : R → X) (H : R → Subgroup G),
    M = Subgroup.centralizer (A : Set G) →
    (∀ r, A ≤ B.centralizer (δ r)) →
    (∀ r, ∀ x y : B.centralizer (δ r), Commute x y) →
    (∀ r, H r ≤ B.centralizer (δ r)) →
    (∀ r, B.centralizer (δ r) ≤ M ∧
      ((B.centralizer (δ r)).subgroupOf M).map M.subtype = B.centralizer (δ r) ∧
      ((H r).subgroupOf M).map M.subtype = H r ∧
      (H r).relIndex (B.centralizer (δ r)) =
        ((H r).subgroupOf M).relIndex ((B.centralizer (δ r)).subgroupOf M)) ∧
    ∀ Δ J : R → ℂ, transferredRegularSum B δ H Δ J =
      ∑ r, Δ r * J r /
        (((H r).subgroupOf M).relIndex ((B.centralizer (δ r)).subgroupOf M) : ℂ)

end Langlands.Endoscopy.Weighted
