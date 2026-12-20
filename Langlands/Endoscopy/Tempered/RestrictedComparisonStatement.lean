import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! # From a restricted sum to a proportionality on all matching tests -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered

universe x f h s u k a z

/-- One local operator distribution and the stable distribution on its endoscopic
partner, prior to identifying their values. -/
structure LocalPair (F : Type f) where
  target : Type h
  matchesTest : F → target → Prop
  op : F → ℂ
  stable : target → ℂ

/-- All the local factors are indexed by the same global components `X`.
`Z` consists of admissible global tests with their transfer data. -/
structure RestrictedComparison (X : Type x) (F : Type f) where
  distinguished : X → LocalPair.{f,h} F
  S : Type s
  [finite : Fintype S]
  tests : S → Type u
  auxiliary : ∀ v, X → LocalPair.{u,k} (tests v)
  archTests : Type a
  arch : X → archTests → ℂ
  Z : Type z
  operatorTerm : X → Z → ℂ
  endoscopicTerm : X → Z → ℂ

attribute [instance] RestrictedComparison.finite

namespace RestrictedComparison

variable {X : Type x} {F : Type f} (D : RestrictedComparison X F)

/-- Restricted comparison before isolation, with the original sign. -/
def Summed [Fintype X] : Prop :=
  ∀ z : D.Z, ∑ x, (D.endoscopicTerm x z - D.operatorTerm x z) = 0

/-- Simultaneous realization of local tests. The two global terms factor
separately, with common archimedean factors and spherical units suppressed. -/
def Factors : Prop :=
  ∀ (f : F) (g : ∀ x, (D.distinguished x).target),
    (∀ x, (D.distinguished x).matchesTest f (g x)) →
    ∀ (p : ∀ v, D.tests v) (q : ∀ v x, (D.auxiliary v x).target),
    (∀ v x, (D.auxiliary v x).matchesTest (p v) (q v x)) →
    ∀ t : D.archTests, ∃ z : D.Z, ∀ x,
      D.operatorTerm x z = (D.distinguished x).op f *
        (∏ v, (D.auxiliary v x).op (p v)) * D.arch x t ∧
      D.endoscopicTerm x z = (D.distinguished x).stable (g x) *
        (∏ v, (D.auxiliary v x).stable (q v x)) * D.arch x t

/-- Existence of transfer separately for each component. -/
def Transfers : Prop :=
  (∀ x f, ∃ g, (D.distinguished x).matchesTest f g) ∧
  ∀ v x p, ∃ q, (D.auxiliary v x).matchesTest p q

end RestrictedComparison

/-- Conditional extraction. Nonvanishing at each retained finite place is
required only for the component whose scalar is sought. -/
def RestrictedComparisonStatement : Prop :=
  ∀ {X : Type x} [Fintype X] {F : Type f}
    (D : RestrictedComparison.{x,f,h,s,u,k,a,z} X F),
    D.Summed → D.Factors → D.Transfers → LinearIndependent ℂ D.arch →
    ∀ x, (∀ v, ∃ p, (D.auxiliary v x).op p ≠ 0) →
    (∃ f, (D.distinguished x).op f ≠ 0) →
    ∃ e : ℂ, e ≠ 0 ∧ ∀ f g, (D.distinguished x).matchesTest f g →
      (D.distinguished x).stable g = e * (D.distinguished x).op f

end Langlands.Endoscopy.Tempered
