import Langlands.Stabilization.Descent.NonstandardDefect
import Langlands.Stabilization.Descent.NonstandardAtPlace
import Langlands.Stabilization.Descent.NonstandardBound

/-! # Using nonstandard correspondence on descended group tests -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Local Endoscopy.Nonstandard
open scoped Local

universe u

variable {F : Type} [Field F] [NumberField F] {A B : Pinned F} {V : Finset (Place F)}
  {P Q : Pins V} {U : Ordinary.{u} A V} {W : Ordinary.{u} B V}

/-- Finite sums of pairs extending products of matching germs, allowing
independent changes by tests vanishing on the exponential germs. -/
def Comparison.germPairs (D : Comparison P Q) (C : Chart U P) (E : Chart W Q) :
    Submodule ℂ (U.input.ordinary.Test × W.input.ordinary.Test) :=
  Submodule.span ℂ {x | (∃ f g, C.Extends f x.1 ∧ E.Extends g x.2 ∧ D.near f g) ∨
    (ExpGerm P (C.realize x.1) 0 ∧ ExpGerm Q (E.realize x.2) 0)}

/-- Choices for VI.5.6 over one global triple. The group isomorphisms
for tests must be those used in specializing the two root data. -/
structure Presentation (T : Triple A B) (V : Finset (Place F)) where
  U : Ordinary.{u} A V
  W : Ordinary.{u} B V
  P : Pins V
  Q : Pins V
  C : Chart U P
  E : Chart W Q
  D : Comparison P Q
  specialize : ∀ v, ∃ s : Specialization T (D.triple v),
    s.first.group = C.identify v ∧ s.second.group = E.identify v
  localData : D.LocalConditions
  source : C.GermConditions
  target : E.GermConditions

/-- A fixed selection of coefficient systems and local data for the
simultaneous induction, made before imposing any comparison. -/
structure Presentations where
  atTriple : ∀ (K : Type) [Field K] [NumberField K] (G H : Pinned K) (T : Triple G H)
    (S : Finset (Place K)), GoodPlaces T S → Presentation.{u} T S

namespace Presentations

variable (M : Presentations.{u})

def Below (n : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (G H : Pinned K) (T : Triple G H),
    inductionBound T < n → ∀ (S : Finset (Place K)) (h : GoodPlaces T S),
      let R := M.atTriple K G H T S h
      R.D.Correspond R.C R.E

/-- One descended pair of group tests at a global nonstandard triple. -/
structure Row (V : Finset (Place F)) where
  G : Pinned F
  H : Pinned F
  T : Triple G H
  good : GoodPlaces T V
  tests : let R := M.atTriple F G H T V good
          ↥(R.D.germPairs R.C R.E)

namespace Row

variable {M} (r : M.Row V)

abbrev model := M.atTriple F r.G r.H r.T V r.good

def first : ℂ := r.model.C.value r.model.D.dg r.tests.val.1
def second : ℂ := r.model.E.value r.model.D.dh r.tests.val.2

end Row

end Presentations

/-- The substitution in VII.5.9 (1), and its sum over any finite
collection of triples in the strict range of the induction. -/
def NonstandardSubstitutionStatement : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (A B : Pinned F) (T : Triple A B)
    (V : Finset (Place F)) (R : Presentation.{u} T V),
    (∀ H, R.C.Represents R.D.dg H → FiniteSlices R.D.first H) →
    (R.D.Correspond R.C R.E ↔
      ∀ x ∈ R.D.germPairs R.C R.E, R.C.value R.D.dg x.1 = R.E.value R.D.dh x.2)) ∧
  ∀ (M : Presentations.{u}) (n : ℕ), M.Below n →
    ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F))
      (J : Type) [Fintype J] (r : J → M.Row V) (c : J → ℂ),
      (∀ j, inductionBound (r j).T < n) →
      (∀ j, (r j).second = (r j).first) ∧
      ∑ j, c j * (r j).second = ∑ j, c j * (r j).first

end Langlands.Stabilization.Descent.Nonstandard
