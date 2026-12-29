import Langlands.Stabilization.Descent.NonstandardChange
import Langlands.Stabilization.Descent.NonstandardExceptional

/-! # A conditional induction step for the global nonstandard comparison -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Local Endoscopy.Nonstandard
open scoped Local Classical

universe u v w t r a x y b z h a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 d

variable {F : Type} [Field F] [NumberField F] {V S : Finset (Place F)}
  {A B : Pinned F} {T : Triple A B}

namespace Presentation

/-- The realizing tensors, their transport and the evaluations used in VII.5.9. -/
structure Conclusion (R : Presentation.{d} T V) : Prop where
  corresponds : R.D.Correspond R.C R.E
  maps : ∃! j, R.D.Identifies j
  first : ∃! x, R.C.Realizes R.D.first R.D.dg x
  second : ∃! y, R.E.Realizes R.D.second R.D.dh y
  transport : ∀ j, R.D.Identifies j → ∀ x y,
    R.C.Realizes R.D.first R.D.dg x → R.E.Realizes R.D.second R.D.dh y → R.D.transport j x = y
  slicesFirst : ∀ H, R.C.Represents R.D.dg H → FiniteSlices R.D.first H
  slicesSecond : ∀ H, R.E.Represents R.D.dh H → FiniteSlices R.D.second H
  equalOnMatches : R.D.EqualOnMatches R.C R.E
  substitute : ∀ p ∈ R.D.germPairs R.C R.E, R.C.value R.D.dg p.1 = R.E.value R.D.dh p.2

/-- Change of places with the proper terms specified before applying the
local weighted comparison or the smaller global comparisons. -/
def ExpansionTo (R : Presentation.{d} T S) (R₀ : Presentation.{d} T V)
    (M : Presentations.{d}) : Prop :=
  ∃ (i : V ⊆ S) (C : Chart R₀.U (retain i R.P)) (E : Chart R₀.W (retain i R.Q))
    (hc : C.GermConditions) (he : E.GermConditions)
    (hp : ∀ v, ∃ s : Specialization T ((R.D.restrict i).triple v),
      s.first.group = C.identify v ∧ s.second.group = E.identify v)
    (f : extra V R.P) (g : extra V R.Q)
    (δ : NilTensor (R.D.restrict i).first) (δ' : NilTensor (R.D.restrict i).second),
    R₀ = R.restrict i C E hc he hp ∧
    (∀ v hv, Matches (R.D.triple v) (R.D.dg v) (R.D.dh v) (f v hv) (g v hv)) ∧
    Expansion i R.C C R.D.first R.D.dg f δ ∧
    Expansion i R.E E R.D.second R.D.dh g δ' ∧
    ∀ j, (R.D.restrict i).Identifies j →
      ProperExpansion.{u,v,w,t,r,a,x,y,b,z,h,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7,d}
        M (inductionBound T) S (R.D.restrict i) j {v : S // v.val ∉ V} δ δ'

/-- Auxiliary twisted calculation at the given or enlarged set of places. -/
def AuxiliaryData (R₀ : Presentation.{d} T V) (M : Presentations.{d}) : Prop :=
  (∃ X : R₀.Exceptional M, X.Conditions) ∨
  ∃ (S : Finset (Place F)) (R : Presentation.{d} T S) (X : R.Exceptional M),
    X.Conditions ∧ ExpansionTo.{u,v,w,t,r,a,x,y,b,z,h,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7,d}
      R R₀ M

end Presentation

/-- Inputs at exactly the rank being added. -/
def Presentations.Layer (M : Presentations.{d}) (n : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (G H : Pinned K) (T : Triple G H),
    inductionBound T = n → ∀ (V : Finset (Place K)) (hV : GoodPlaces T V),
    Presentation.AuxiliaryData.{u,v,w,t,r,a,x,y,b,z,h,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7,d}
      (M.atTriple K G H T V hV) M

/-- Single-triple and simultaneous forms of the step, including substitution
in finite weighted sums of descended tests up to and including rank `n`. -/
def NonstandardInductionStatement : Prop :=
  ∀ (M : Presentations.{d}) (n : ℕ), M.Below n →
    (∀ (K : Type) [Field K] [NumberField K] (G H : Pinned K) (T : Triple G H),
      inductionBound T = n → ∀ (V : Finset (Place K)) (hV : GoodPlaces T V),
      let R := M.atTriple K G H T V hV
      Presentation.AuxiliaryData.{u,v,w,t,r,a,x,y,b,z,h,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7,d}
        R M → R.Conclusion) ∧
    (Presentations.Layer.{u,v,w,t,r,a,x,y,b,z,h,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7,d} M n →
      M.Below (n + 1) ∧
      ∀ (K : Type) [Field K] [NumberField K] (V : Finset (Place K))
        (J : Type) [Fintype J] (p : J → M.Row V) (c : J → ℂ),
        (∀ i, inductionBound (p i).T ≤ n) →
        (∀ i, (p i).second = (p i).first) ∧
        ∑ i, c i * (p i).second = ∑ i, c i * (p i).first)

end Langlands.Stabilization.Descent.Nonstandard
