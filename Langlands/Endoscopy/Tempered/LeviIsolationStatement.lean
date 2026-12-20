import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! # Isolating components by the combined Levi pairing -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered

universe x v y i l

/-- Local traces with their coefficients on the global component set. -/
structure LeviTests (X : Type x) where
  V : Type v
  [places : Fintype V]
  Y : V → Type y
  I : V → Type i
  [members : ∀ v, Fintype (I v)]
  trace : ∀ v, I v → Y v → ℂ
  label : ∀ v, I v → X → ℂ

attribute [instance] LeviTests.places LeviTests.members

/-- The common archimedean factor on a decomposable test. -/
def LeviTests.value {X : Type x} (D : LeviTests X) (x : X) (t : ∀ v, D.Y v) : ℂ :=
  ∏ v, ∑ i, D.label v i x * D.trace v i (t v)

/-- Every dual label occurs, allowing a scalar from the choice of base point. -/
def LeviTests.Covers {X : Type x} (D : LeviTests X) {Λ : Type l} [Monoid Λ]
    (coord : X → (Λ →* ℂ)) : Prop :=
  ∀ ξ : Λ, ∃ i : ∀ v, D.I v, ∃ c : ℂ, c ≠ 0 ∧
    ∀ x, ∏ v, D.label v (i v) x = c * coord x ξ

/-- Independence on decomposable tests, conditional on local trace independence
and coverage of the dual labels. -/
def LeviIsolationStatement : Prop :=
  ∀ {X : Type x} [Fintype X] (D : LeviTests.{x,v,y,i} X)
    [∀ v, Nonempty (D.Y v)] {Λ : Type l} [Monoid Λ] (coord : X → (Λ →* ℂ)),
    Function.Injective coord → D.Covers coord →
    (∀ v, LinearIndependent ℂ (D.trace v)) → LinearIndependent ℂ D.value

end Langlands.Endoscopy.Tempered
