import Langlands.Stabilization.Descent.NonstandardSubstitution
import Langlands.Stabilization.Descent.ChamberFibre

/-! # Separating the maximal term in MW VII.9.7 -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Local Endoscopy.Nonstandard StableParameters
open scoped Local

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {A B : Pinned F} {P Q : Pins V} {U : Ordinary.{u} A V} {W : Ordinary.{u} B V}

namespace Auxiliary

variable (L : Auxiliary U W)

abbrev Test := (L.system.input L.index).ordinary.Test
abbrev coords := (L.parameters.data L.index).source
abbrev rank := (L.system.input L.index).X.dimSC

/-- Terms other than the unique maximal term in VII.9.7.
The weight is the order of the Weyl group of the descended group. -/
structure Smaller (M : Presentations.{u}) where
  J : Type
  [finite : Fintype J]
  row : L.Test → J → M.Row V
  weight : J → ℕ
  strict : ∀ t j, inductionBound (row t j).T < L.rank

attribute [instance] Smaller.finite

variable {L} {M : Presentations.{u}} (S : L.Smaller M)

def Smaller.subsum (t : L.Test) (side : M.Row V → ℂ) : ℂ :=
  ∑ j, (L.constant : ℂ) * (S.weight j : ℂ) * side (S.row t j)

/-- The normalization of VII.5.1 (6), retaining the maximal contribution
with the factor $|W^{\bar G}|$ of VII.5.8 (4). -/
def Smaller.total (H : Chambers L.coords) (p : Pair L.coords) (t : L.Test)
    (side : M.Row V → ℂ) (maximal : ℂ) : ℂ :=
  ((Nat.card (L.coords.central p.mu) : ℂ) * (Nat.card (H.fix p) : ℂ))⁻¹ *
    (S.subsum t side + (L.constant : ℂ) * (Nat.card (L.coords.central p.mu) : ℂ) * maximal)

variable (H : Chambers L.coords) (D : Comparison P Q) (C : Chart U P) (E : Chart W Q)

/-- The expansion before nonstandard substitution, averaged over normalized pairs. -/
def Smaller.endoscopic : Prop :=
  ∀ t, L.parameters.AE L.index L.z ((L.system.input L.index).ordinary.classOf t) =
    (Nat.card (H.fibre L.z) : ℂ)⁻¹ *
      ∑ᶠ p ∈ H.fibre L.z, S.total H p t Presentations.Row.second (E.value D.dh (L.second t))

/-- Evaluation of the expression with first-side terms by the invariant descent. -/
def Smaller.invariant : Prop :=
  ∀ t, ∀ p ∈ H.fibre L.z,
    (L.parameters.data L.index).invariant L.z ((L.system.input L.index).ordinary.classOf t) =
      S.total H p t Presentations.Row.first (C.value D.dg (L.first t))

end Auxiliary

/-- Given the two descent expansions, derive the correction with its
coefficient and then apply exceptional VI.5.4 and lifting. -/
def NonstandardCorrectionStatement : Prop :=
  ∀ (M : Presentations.{u}) (F : Type) [Field F] [NumberField F]
    (A B : Pinned F) (T : Triple A B) (V : Finset (Place F)) (h : GoodPlaces T V),
    let R := M.atTriple F A B T V h
    ∀ (L : Auxiliary R.U R.W) (H : Chambers L.coords) (S : L.Smaller M),
    inductionBound T = L.rank → M.Below (inductionBound T) →
    (L.parameters.data L.index).CentreCompatibility →
    S.endoscopic H R.D R.E → S.invariant H R.D R.C →
    R.D.Corrected R.C R.E L ∧
    ((∀ i, (L.parameters.data i).RationalLocalization) →
      L.parameters.EndoscopicLocalization → L.parameters.ExceptionalVI54Statement →
      (∀ J, R.C.Represents R.D.dg J → FiniteSlices R.D.first J) →
      (∀ J, R.E.Represents R.D.dh J → FiniteSlices R.D.second J) →
      R.D.Lifts R.C R.E L →
      (∀ t, R.D.difference R.C R.E L t = 0) ∧ R.D.Correspond R.C R.E)

end Langlands.Stabilization.Descent.Nonstandard
