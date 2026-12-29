import Langlands.Endoscopy.Classification.AuxiliaryTraceWeights

/-! # Coefficients of convergent series of restricted traces -/

noncomputable section
set_option autoImplicit false
open scoped Classical ComplexOrder
namespace Langlands.Endoscopy.Classification
universe g r v n j z

namespace LocalGroup

/-- The restricted character itself identifies the label. -/
abbrev RestrictionLabel (H : LocalGroup.{g}) := Set.range (fun π : H.Irr.{g,r} =>
  fun t : H.IdentityTest => H.theta π t.val)

def restrictionLabel (H : LocalGroup.{g}) (π : H.Irr.{g,r}) : H.RestrictionLabel.{g,r} :=
  ⟨_, π, rfl⟩

/-- Positivity bounds a single term by the corresponding finite coefficient.
Once the labels are confined to a finite set, pointwise summation recovers the
sums on each label even for complex weights. -/
structure TraceSeries {L : Type j} {T : Type z} (tr : L → T → ℂ) (square : T → Prop) : Prop where
  independent : LinearIndependent ℂ tr
  positive : ∀ d : L →₀ ℂ, (∀ t, square t → 0 ≤ Finsupp.linearCombination ℂ tr d t) →
    ∀ l, 0 ≤ d l
  bound : ∀ {I : Type n} (p : I → L) (a : I → ℂ) (d : L →₀ ℂ),
    (∀ t, square t → ∀ i, 0 ≤ a i * tr (p i) t) →
    (∀ t, HasSum (fun i => a i * tr (p i) t) (Finsupp.linearCombination ℂ tr d t)) →
    ∀ i, 0 ≤ a i ∧ a i ≤ d (p i)
  extract : ∀ {I : Type n} (p : I → L) (a : I → ℂ) (s : Finset L) (M : T → ℂ),
    (∀ i, a i ≠ 0 → p i ∈ s) → (∀ t, HasSum (fun i => a i * tr (p i) t) (M t)) →
    ∃ d : L →₀ ℂ, d.support ⊆ s ∧ Finsupp.linearCombination ℂ tr d = M ∧
      ∀ l, HasSum (fun i => if p i = l then a i else 0) (d l)

end LocalGroup

open LocalGroup

/-- The distinguished factor and the products at a finite set of auxiliary
places, allowing positive normalizations depending on the product label. -/
def LateTraceSeriesStatement : Prop :=
  (∀ (H : LocalGroup.{g}) [H.haar.Regular] [H.haar.IsMulRightInvariant],
    (H.identity.toSubgroup.index = 1 ∨ H.identity.toSubgroup.index = 2) →
      TraceSeries.{n,g,g} (fun l : H.RestrictionLabel.{g,r} => l.val) H.IsIdentitySquare) ∧
  ∀ {V : Type v} [Fintype V] (H : V → LocalGroup.{g})
    [∀ v, (H v).haar.Regular] [∀ v, (H v).haar.IsMulRightInvariant],
    (∀ v, (H v).identity.toSubgroup.index = 1 ∨ (H v).identity.toSubgroup.index = 2) →
    ∀ (c : (∀ v, (H v).RestrictionLabel.{g,r}) → ℝ), (∀ l, 0 < c l) →
      TraceSeries.{n,max v g,max v g}
        (fun l (t : ∀ v, (H v).IdentityTest) => (c l : ℂ) * ∏ v, (l v).val (t v))
        (fun t => ∀ v, (H v).IsIdentitySquare (t v))

end Langlands.Endoscopy.Classification
