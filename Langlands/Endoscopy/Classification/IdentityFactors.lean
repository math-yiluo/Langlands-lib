import Langlands.Endoscopy.Classification.SquareSelection

/-! # Convolution squares formed within the identity subgroup -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open HarmonicAnalysis Hecke MeasureTheory
open scoped Classical
universe g k

namespace LocalGroup
variable (H : LocalGroup.{g})

/-- The convolution uses the full Haar measure on the zero extensions. -/
def SupportedSquare (t : H.IdentityTest) : Prop :=
  ∃ f : H.IdentityTest,
    t.val = TestFunction.convolution H.haar (TestFunction.adjoint f.val) f.val

end LocalGroup

namespace LocalGroup
variable {V : Type} (H : V → LocalGroup.{g}) {M : Type k} [AddMonoid M]

/-- Separate additivity on the space of identity-supported tests. -/
def AdditiveProduct (T : (∀ v, (H v).IdentityTest) → M) : Prop :=
  ∀ (t : ∀ v, (H v).IdentityTest) v (s p q : (H v).IdentityTest), s.val = p.val + q.val →
    T (Function.update t v s) = T (Function.update t v p) + T (Function.update t v q)

end LocalGroup

/-- The sign-symmetrized tests are sums of two supported squares. Thus an
additive product test map can be checked on supported squares alone. -/
def IdentityFactorsStatement : Prop :=
  (∀ (H : LocalGroup.{g}) [H.haar.IsMulRightInvariant] (t : H.IdentityTest),
    H.IsIdentitySquare t → ∃ p q : H.IdentityTest, H.SupportedSquare p ∧
      H.SupportedSquare q ∧ t.val = p.val + q.val) ∧
  ∀ {V : Type} [Fintype V] (H : V → LocalGroup.{g}) [∀ v, (H v).haar.IsMulRightInvariant]
    {M : Type k} [AddMonoid M] (S : AddSubmonoid M) (T : (∀ v, (H v).IdentityTest) → M),
    LocalGroup.AdditiveProduct H T →
    (∀ t, (∀ v, (H v).SupportedSquare (t v)) → T t ∈ S) →
    ∀ t, (∀ v, (H v).IsIdentitySquare (t v)) → T t ∈ S

end Langlands.Endoscopy.Classification
