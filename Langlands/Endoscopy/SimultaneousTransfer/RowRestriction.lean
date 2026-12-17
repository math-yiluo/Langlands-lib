import Langlands.Endoscopy.SimultaneousTransfer

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer

universe u v

namespace Matching

variable {A B C E : Tests.{u,v}}

/-- Regular points on the smaller stable space where both transfer formulas
apply. At such a point the restriction of a stable orbital form is one form up
to scale. The source comparison is imposed on individual orbital forms. -/
def Restricts (m : Matching A B) (n : Matching C E) (c : A.Q →ₗ[ℂ] C.Q)
    (r : B.Q →ₗ[ℂ] E.Q) : Prop :=
  ∃ s : Set n.regular,
    (∀ x y, (∀ j ∈ s, E.eval j.val x = E.eval j.val y) → x = y) ∧
    ∀ k ∈ s, ∃ (j : m.regular) (b : ℂ) (w : A.Index → C.Index →₀ ℂ),
      (∀ y, E.eval k.val (r y) = b * B.eval j.val y) ∧
      (∀ i ∈ (m.coeff j).support, ∀ x,
        A.eval i x = Finsupp.linearCombination ℂ C.eval (w i) (c x)) ∧
      n.coeff k = b • Finsupp.linearCombination ℂ w (m.coeff j)

/-- For irrelevant restrictions the regular orbital forms come from empty
ambient matching sums. There is no transfer on the smaller group here. -/
def EmptyRestriction (m : Matching A B) (r : B.Q →ₗ[ℂ] E.Q) : Prop :=
  ∃ s : Set E.Index,
    (∀ x, (∀ k ∈ s, E.eval k x = 0) → x = 0) ∧
    ∀ k ∈ s, ∃ (j : m.regular) (b : ℂ),
      (∀ y, E.eval k (r y) = b * B.eval j.val y) ∧ m.coeff j = 0

end Matching

/-- Relevant constant-term comparison and the irrelevant vanishing test.
The first clause also applies to a change of auxiliary data or an automorphism. -/
def RowRestrictionStatement : Prop :=
  (∀ (A B C E : Tests.{u,v}) (m : Matching A B) (n : Matching C E)
    (c : A.Q →ₗ[ℂ] C.Q) (r : B.Q →ₗ[ℂ] E.Q), m.Restricts n c r →
    ∀ T S, m.IsTransfer T → n.IsTransfer S → r.comp T = S.comp c) ∧
  (∀ (A B E : Tests.{u,v}) (m : Matching A B) (r : B.Q →ₗ[ℂ] E.Q),
    m.EmptyRestriction r → ∀ T, m.IsTransfer T → r.comp T = 0)

end Langlands.Endoscopy.SimultaneousTransfer
