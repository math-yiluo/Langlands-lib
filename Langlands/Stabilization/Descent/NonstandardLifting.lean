import Langlands.Stabilization.Descent.NonstandardSubstitution
import Langlands.Stabilization.Descent.NonstandardProductGerm

/-! # Lifting by linear combinations of descended stable classes -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Local Endoscopy.Nonstandard
open scoped Local

universe u

variable {F : Type} [Field F] [NumberField F] {A B : Pinned F} {V : Finset (Place F)}
  {P Q : Pins V} {U : Ordinary.{u} A V} {W : Ordinary.{u} B V}

def Ordinary.stableClass (U : Ordinary.{u} A V) :=
  U.input.stable.classOf.comp U.input.ordinary.classOf

/-- Allow changes of both representatives in the stable test quotients. -/
def Auxiliary.stablePairs (L : Auxiliary U W) :
    Submodule ℂ (U.input.ordinary.Test × W.input.ordinary.Test) :=
  Submodule.span ℂ {x | ∃ t, U.stableClass x.1 = U.stableClass (L.first t) ∧
    W.stableClass x.2 = W.stableClass (L.second t)}

/-- Every first product germ occurs in a pair from the given subspace
which also belongs to the span of matching germs. -/
def Comparison.Covers (D : Comparison P Q) (C : Chart U P) (E : Chart W Q)
    (S : Submodule ℂ (U.input.ordinary.Test × W.input.ordinary.Test)) : Prop :=
  ∀ f, ∃ x ∈ S ⊓ D.germPairs C E, C.Extends f x.1

/-- A criterion for the last implication of VII.9.7, including the case of
auxiliary descent with stable coefficients. -/
def NonstandardLiftingStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (A B : Pinned F) (V : Finset (Place F))
    (U : Ordinary.{u} A V) (W : Ordinary.{u} B V) (P Q : Pins V)
    (C : Chart U P) (E : Chart W Q) (D : Comparison P Q),
    D.LocalConditions → C.GermConditions → E.GermConditions →
    (∀ H, C.Represents D.dg H → FiniteSlices D.first H) →
    (∀ H, E.Represents D.dh H → FiniteSlices D.second H) →
    (∀ S, D.Covers C E S →
      (D.Correspond C E ↔ ∀ x ∈ S ⊓ D.germPairs C E, C.value D.dg x.1 = E.value D.dh x.2)) ∧
    ∀ L : Auxiliary U W, U.input.IsStable U.unipotent → W.input.IsStable W.unipotent →
      D.Covers C E L.stablePairs → (∀ t, D.difference C E L t = 0) → D.Correspond C E

end Langlands.Stabilization.Descent.Nonstandard
