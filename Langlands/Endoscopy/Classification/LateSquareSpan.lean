import Langlands.Endoscopy.Classification.IdentityFactors

/-! # Generating identity-component tests by sign-symmetrized squares -/

noncomputable section
set_option autoImplicit false
open Langlands.HarmonicAnalysis
open scoped Classical
namespace Langlands.Endoscopy.Classification
universe g k

/-- The identity-supported functions form a subtype of the full test space.
State separate homogeneity on the underlying Schwartz–Bruhat functions. -/
def LocalGroup.HomogeneousProduct {V : Type} (H : V → LocalGroup.{g})
    {M : Type k} [AddCommGroup M] [Module ℂ M] (T : (∀ v, (H v).IdentityTest) → M) : Prop :=
  ∀ (t : ∀ v, (H v).IdentityTest) v (c : ℂ) (s p : (H v).IdentityTest), s.val = c • p.val →
    T (Function.update t v s) = c • T (Function.update t v p)

/-- Local generation and its extension to simultaneous membership of
separately linear products in a fixed submodule. -/
def LateSquareSpanStatement : Prop :=
  (∀ (H : LocalGroup.{g}), (H.identity.toSubgroup.index = 1 ∨ H.identity.toSubgroup.index = 2) →
    ∀ t : H.IdentityTest, t.val ∈ Submodule.span ℂ
      {f : SchwartzBruhat H.X | ∃ b : H.IdentityTest, H.IsIdentitySquare b ∧ b.val = f}) ∧
  ∀ {V : Type} [Fintype V] (H : V → LocalGroup.{g}),
    (∀ v, (H v).identity.toSubgroup.index = 1 ∨ (H v).identity.toSubgroup.index = 2) →
    ∀ {M : Type k} [AddCommGroup M] [Module ℂ M] (S : Submodule ℂ M)
      (T : (∀ v, (H v).IdentityTest) → M),
      LocalGroup.AdditiveProduct H T → LocalGroup.HomogeneousProduct H T →
      (∀ t, (∀ v, (H v).IsIdentitySquare (t v)) → T t ∈ S) → ∀ t, T t ∈ S

end Langlands.Endoscopy.Classification
