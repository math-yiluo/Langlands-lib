import Langlands.Stabilization.Descent.NonstandardCorrection
import Langlands.Stabilization.Descent.NonstandardEnlargement
import Langlands.Stabilization.Descent.NonstandardProductTransfer

/-! The exceptional step of VII.9.7, with an optional enlargement as in VII.9.6. -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Local Endoscopy.Nonstandard StableParameters
open scoped Local Classical

universe u

variable {F : Type} [Field F] [NumberField F] {V S : Finset (Place F)}
  {A B : Pinned F} {T : Triple A B}

namespace Presentation

variable (R : Presentation.{u} T S)

/-- Keep the local specializations at the old places and change global charts. -/
def restrict (h : V ⊆ S) {U : Ordinary.{u} A V} {W : Ordinary.{u} B V}
    (C : Chart U (retain h R.P)) (E : Chart W (retain h R.Q))
    (hc : C.GermConditions) (he : E.GermConditions)
    (hp : ∀ v, ∃ s : Specialization T ((R.D.restrict h).triple v),
      s.first.group = C.identify v ∧ s.second.group = E.identify v) :
    Presentation.{u} T V where
  U := U
  W := W
  P := retain h R.P
  Q := retain h R.Q
  C := C
  E := E
  D := R.D.restrict h
  specialize := hp
  localData := ⟨fun v => R.localData.transfer (incl h v),
    fun v => R.localData.parameters (incl h v)⟩
  source := hc
  target := he

/-- The two changes of level, including the paired proper Levi terms. -/
def Enlarges (R₀ : Presentation.{u} T V) : Prop :=
  ∃ (h : V ⊆ S) (C : Chart R₀.U (retain h R.P)) (E : Chart R₀.W (retain h R.Q))
    (hc : C.GermConditions) (he : E.GermConditions)
    (hp : ∀ v, ∃ s : Specialization T ((R.D.restrict h).triple v),
      s.first.group = C.identify v ∧ s.second.group = E.identify v)
    (a : extra V R.P) (b : extra V R.Q)
    (z : NilTensor (R.D.restrict h).first) (z' : NilTensor (R.D.restrict h).second),
    R₀ = R.restrict h C E hc he hp ∧
    (∀ v hv, Matches (R.D.triple v) (R.D.dg v) (R.D.dh v) (a v hv) (b v hv)) ∧
    Expansion h R.C C R.D.first R.D.dg a z ∧
    Expansion h R.E E R.D.second R.D.dh b z' ∧
    ∀ j, (R.D.restrict h).Identifies j →
      ProperTerms (R.D.restrict h) j {v : S // v.val ∉ V} z z'

/-- The exceptional auxiliary calculation for a single triple. -/
structure Exceptional (M : Presentations.{u}) where
  L : Auxiliary R.U R.W
  chambers : Chambers L.coords
  smaller : L.Smaller M
  germs : Germs R.D
  branches : germs.BranchSum
  factors : branches.Factors
  test : (∀ v, (branches.R v).aux.Q) → L.Test

variable {R} {M : Presentations.{u}}

structure Exceptional.Conditions (X : R.Exceptional M) : Prop where
  dimension : inductionBound T = X.L.rank
  centre : (X.L.parameters.data X.L.index).CentreCompatibility
  endoscopic : X.smaller.endoscopic X.chambers R.D R.E
  invariant : X.smaller.invariant X.chambers R.D R.C
  rational : ∀ i, (X.L.parameters.data i).RationalLocalization
  localization : X.L.parameters.EndoscopicLocalization
  exceptional : X.L.parameters.ExceptionalVI54Statement
  stableFirst : R.U.input.IsStable R.U.unipotent
  stableSecond : R.W.input.IsStable R.W.unipotent
  slicesFirst : ∀ J, R.C.Represents R.D.dg J → FiniteSlices R.D.first J
  slicesSecond : ∀ J, R.E.Represents R.D.dh J → FiniteSlices R.D.second J
  connected : ∀ v, Subsingleton (X.branches.R v).Γ
  separates : ∀ v, (X.branches.R v).Separates
  orbital : X.factors.Orbital
  products : X.factors.Products R.C R.E X.L X.test

/-- Work directly at the given places or after an enlargement. -/
def ExceptionalReduction (R₀ : Presentation.{u} T V) (M : Presentations.{u}) : Prop :=
  (∃ X : R₀.Exceptional M, X.Conditions) ∨
  ∃ (S : Finset (Place F)) (R : Presentation.{u} T S) (X : R.Exceptional M),
    X.Conditions ∧ R.Enlarges R₀

end Presentation

def NonstandardExceptionalStatement : Prop :=
  ∀ (M : Presentations.{u}) (F : Type) [Field F] [NumberField F]
    (A B : Pinned F) (T : Triple A B) (V : Finset (Place F)) (R : Presentation.{u} T V),
    M.Below (inductionBound T) →
    (∀ X : R.Exceptional M, X.Conditions →
      (∀ t, R.D.difference R.C R.E X.L t = 0) ∧ R.D.Correspond R.C R.E) ∧
    (R.ExceptionalReduction M → R.D.Correspond R.C R.E)

end Langlands.Stabilization.Descent.Nonstandard
