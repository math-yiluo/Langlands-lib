import Langlands.Stabilization.Descent.NonstandardSlices

/-! # Joint germs of products of Lie algebra tests -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Local Filter
open scoped Local _root_.Topology

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {P : Pins V}

/-- Finite linear combinations as functions on the product Lie algebra. -/
def lieSum (P : Pins V) :=
  Finsupp.linearCombination ℂ (productTest P)

/-- The same combinations paired with a tensor of nilpotent distributions. -/
def nilSum (R : ∀ v, Rows (P v)) (x : NilTensor R) :=
  Finsupp.linearCombination ℂ (fun f : TestFamily P =>
    productEvaluation (spaces R) (nilSpaces R) f x)

/-- The evaluation factors through the joint germ at the nilpotent fibre. -/
def NonstandardProductGermStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (P : Pins V)
    (R : ∀ v, Rows (P v)) (_ : ∀ v, NilParameter (P v))
    (a : TestFamily P →₀ ℂ),
    (∀ X : LieFamily P, (∀ v, X v ∈ nilCone (P v)) →
      ∀ᶠ Y in 𝓝 X, lieSum P a Y = 0) →
    ∀ x : NilTensor R, nilSum R x a = 0

end Langlands.Stabilization.Descent.Nonstandard
