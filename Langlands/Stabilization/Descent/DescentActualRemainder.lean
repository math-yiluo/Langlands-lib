import Langlands.Stabilization.Descent.DescentSaturatedDatum
import Langlands.Stabilization.Descent.ParticularDual
import Langlands.Stabilization.Descent.ParticularLift

/-! # The complement of the maximal term for the auxiliary occurrence -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.Stabilization.Descent

open Langlands.Global StableParameters DescentRefinement
open DescentMaximalFibre DescentSaturatedDatum PrenormParameters
open Endoscopy.Nonstandard Nonstandard Nonstandard.Local
open scoped Classical

universe u v w r

namespace DescentActualRemainder

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {A B : Pinned F} {U : Ordinary.{u} A V} {W : Ordinary.{u} B V}
  (L : Auxiliary U W) (M : Presentations.{u})

/-- Use the system, parameters and index of the given auxiliary occurrence. -/
abbrev expansion (P : L.parameters.Places) (D : L.parameters.Centralizers)
    (H : ∀ i, Chambers (L.parameters.data i).source) : Expansion.{u} F V :=
  ⟨L.system, L.parameters, P, D, L.index, H⟩

/-- A fixed triple index and the presentations on the complement only. -/
structure Data where
  P : L.parameters.Places
  D : L.parameters.Centralizers
  H : ∀ i, Chambers (L.parameters.data i).source
  K : (expansion L P D H).Torus
  p : Pair L.coords
  maximal : ParticularDual.Maximal (L.system.input L.index).X
  z₀ : K.Triple p
  [finite : Fintype (K.Triple p)]
  row : L.Test → {y : K.Triple p // y ≠ z₀} → M.Row V

attribute [instance] Data.finite

namespace Data

variable {L M} (X : Data L M)

abbrev E := expansion L X.P X.D X.H
abbrev Other := {y : X.K.Triple X.p // y ≠ X.z₀}

/-- The order of the child Weyl centralizer, defined on all triples. -/
def weight (y : X.K.Triple X.p) : ℕ :=
  Nat.card ((X.E.B (X.K.q y.1)).central y.2.val.mu)

structure Inputs : Prop where
  particular : (L.system.input L.index).X.Particular
  pair : X.p ∈ (X.H L.index).fibre L.z
  central : L.coords.central X.p.mu = ⊤
  member : Over X.K X.p X.maximal.D X.z₀
  lift : ParticularLift.Raw X.K X.p X.z₀.1 X.z₀.2.val
  rows : ∀ t (y : X.Other), Nonempty
    (Incidence X.K X.p X.maximal.D y.val (X.row t y).T)

/-- A comparison may vary with the test. Its Weyl identification is the one
in the individual comparison, including at the distinguished index. -/
def Weights (C : DescentComparison.Data.{u,v,w,r} X.K X.p) : Prop :=
  ∀ h (y : X.K.J X.p C.Y C.π h),
    Nonempty ((X.E.B (X.K.q y.val.1)).central y.val.2.val.mu ≃ (C.Y.o h).weyl) →
    X.weight y.val = Nat.card (C.Y.o h).weyl

def Proper : Prop :=
  ∀ t (y : X.Other), DescentMaximal.Nonsaturated L.rank (X.row t y).T

/-- Every other triple remains, with its own weight, even over the maximal projection. -/
def remainder (h : X.Proper) : DescentMaximal.Remainder L M where
  J := X.Other
  row := X.row
  weight y := X.weight y.val
  proper := h

structure Result : Prop where
  parent : (X.H L.index).fibre L.z = {X.p}
  fix : (X.H L.index).fix X.p = {1}
  count : Count X.K X.p X.maximal.D X.z₀
  maximalWeight : X.weight X.z₀ = Nat.card (L.coords.central X.p.mu)
  comparison : ∀ C : DescentComparison.Data.{u,v,w,r} X.K X.p,
    Projected X.K X.p X.maximal.D X.z₀ C ∧ X.Weights C
  components : ∀ (y : X.K.Triple X.p) {G H : Pinned F} (T : Triple G H)
    (a : Incidence X.K X.p X.maximal.D y T), Components a X.z₀
  proper : X.Proper

end Data
end DescentActualRemainder

/-- Subtract the single admissible triple found in the particular expansion. -/
def DescentActualRemainderStatement : Prop :=
  ChamberParametersStatement → ChamberFibreStatement →
  DescentMaximalFibreStatement.{u,v,w,r} → DescentSaturatedDatumStatement.{u} →
  NonstandardProfilesStatement → DescentCyclesStatement → DescentFitsStatement →
  DescentSourceMarkingStatement → ParticularCentreStatement → DescentSourceNormStatement →
  DescentSourceTransportStatement → DescentDualNormsStatement → DescentDualDatumStatement →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {A B : Pinned F} {T : Triple A B} (R : Presentation.{u} T V)
    (L : Auxiliary R.U R.W) (M : Presentations.{u}) (X : DescentActualRemainder.Data L M),
    X.Inputs → X.Result.{u,v,w,r}

end Langlands.Stabilization.Descent
