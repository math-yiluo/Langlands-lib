import Langlands.Stabilization.Descent.NonstandardDirectProduct
import Langlands.Stabilization.Descent.NonstandardDiagramProduct
import Langlands.Stabilization.Descent.NonstandardIdentity
import Langlands.Stabilization.Descent.NonstandardNormalization
import Langlands.Stabilization.Descent.NonstandardRowsScale

/-! # Factoring the induction step for nonstandard triples -/

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Local Endoscopy.Nonstandard
open scoped Local Classical

universe u v w t r a x y b z h a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 d

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

namespace Presentation

/-- Inductive reductions at bound `n`. In a product the bounds of the factors
may both equal `n`. Only `smaller` appeals directly to strict global induction. -/
inductive Decomposition (M : Presentations.{d}) (n : ℕ) :
    ∀ {A B : Pinned F} {T : Triple A B}, Presentation.{d} T V → Prop where
  | smaller {A B : Pinned F} {T : Triple A B} (good : GoodPlaces T V) (lt : inductionBound T < n) :
      Decomposition M n (M.atTriple F A B T V good)
  | diagonal {A : Pinned F} {T : Triple A A} {P : Pins V} {U : Ordinary.{d} A V}
      (C : Chart U P) (D : Comparison P P)
      (s : ∀ v, ∃ i : Specialization T (D.triple v),
        i.first.group = C.identify v ∧ i.second.group = C.identify v)
      (l : D.LocalConditions) (g : C.GermConditions)
      (haar : D.dh = D.dg) (fixed : ∀ v X, (D.triple v).lieMap X = X)
      (finite : ∀ H, C.Represents D.dg H → FiniteSlices D.first H) :
      Decomposition M n (T := T) ⟨U, U, P, P, C, C, D, s, l, g, g⟩
  | auxiliary {A B : Pinned F} {T : Triple A B} {R : Presentation.{d} T V}
      (data : AuxiliaryData.{u,v,w,t,r,a,x,y,b,z,h,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7,d}
        R M) : Decomposition M n R
  | rescale {A B : Pinned F} {T : Triple A B} {R : Presentation.{d} T V}
      (good : GoodPlaces T V) (k m : ℕ) (dims : ∀ v, RegularDimensions (R.Q v) k m)
      (geom : ∀ X : R.Rescaling, X.Normalized → X.Geometric)
      (part : ∀ X : R.Rescaling, X.Normalized → GoodPlaces X.globalTriple V →
        inductionBound X.globalTriple = inductionBound T →
        ∀ (e : X.RowsExist) (l : (X.comparison e).LocalConditions),
          Decomposition M n (X.rebuild e l)) : Decomposition M n R
  | product {A B C D G H : Pinned F} {T : Triple A B} {S : Triple C D} {U : Triple G H}
      {R : Presentation.{d} T V} {L : Presentation.{d} S V} {W : Presentation.{d} U V}
      (i : Bound.Factor T U) (j : Bound.Factor S U)
      (cover : ∀ k, k ∈ Set.range i.vertex ∨ k ∈ Set.range j.vertex)
      (p : R.Product L W) (reg : p.Regular)
      (first : Decomposition M n R) (second : Decomposition M n L) : Decomposition M n W

end Presentation

/-- Inputs at the new integer, including decompositions into factors. -/
def Presentations.Factored (M : Presentations.{d}) (n : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A B : Pinned K) (T : Triple A B),
    inductionBound T = n → ∀ (S : Finset (Place K)) (good : GoodPlaces T S),
    Presentation.Decomposition.{u,v,w,t,r,a,x,y,b,z,h,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7,d}
      M n (M.atTriple K A B T S good)

/-- Reduction to the auxiliary calculations with strict global induction,
then the non-strict substitution used after this step of VI.5.8. -/
def NonstandardFactorizationStatement : Prop :=
  ∀ (M : Presentations.{d}) (n : ℕ), M.Below n →
    (∀ (K : Type) [Field K] [NumberField K] (A B : Pinned K) (T : Triple A B),
      inductionBound T ≤ n → ∀ (S : Finset (Place K)) (R : Presentation.{d} T S),
      Presentation.Decomposition.{u,v,w,t,r,a,x,y,b,z,h,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7,d}
        M n R → R.Conclusion) ∧
    (Presentations.Factored.{u,v,w,t,r,a,x,y,b,z,h,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7,d} M n →
      M.Below (n + 1) ∧
      ∀ (K : Type) [Field K] [NumberField K] (S : Finset (Place K))
        (J : Type) [Fintype J] (p : J → M.Row S) (c : J → ℂ),
        (∀ i, inductionBound (p i).T ≤ n) →
        (∀ i, (p i).second = (p i).first) ∧
        ∑ i, c i * (p i).second = ∑ i, c i * (p i).first)

end Langlands.Stabilization.Descent.Nonstandard
