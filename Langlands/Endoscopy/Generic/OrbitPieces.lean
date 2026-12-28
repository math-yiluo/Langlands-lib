import Langlands.Endoscopy.Weighted.SimplyConnectedOrbits
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Topology.Continuous

/-! # Continuous lists of orbit representatives on measurable pieces -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Weighted MulAction
universe u v o i

/-- A finite measurable cover with continuous orbit representatives of
fixed length on each piece. One fixed index on the piece represents the
orbit of the distinguished point. -/
def OrbitPieces (R : Type u) [Group R] {V : Type v} [MulAction R V] [TopologicalSpace V]
    {Ω : Type o} [TopologicalSpace Ω] [MeasurableSpace Ω] (A : Ω → Set V) (x : Ω → V) : Prop :=
  ∃ S : Set (Set Ω), S.Finite ∧ (∀ w, ∃ s ∈ S, w ∈ s) ∧
    ∀ s ∈ S, MeasurableSet s ∧ ∃ (n : ℕ) (f : Fin n → Ω → V) (j : Fin n),
      (∀ i, Continuous (f i)) ∧ ∀ w ∈ s,
        LieOrbitRepresentatives R (A w) (fun i => f i w) ∧ x w ∈ orbit R (f j w)

/-- Finite candidate lists with measurable activity and orbit coincidences
can be thinned to moving transversals on a finite measurable cover. -/
def OrbitPiecesStatement : Prop :=
  ∀ (R : Type u) [Group R] {V : Type v} [MulAction R V] [TopologicalSpace V]
    {Ω : Type o} [TopologicalSpace Ω] [MeasurableSpace Ω] (A : Ω → Set V) (x : Ω → V)
    {I : Type i} [Finite I] (f : I → Ω → V) (U : I → Set Ω),
    (∀ w, x w ∈ A w) → (∀ w, ∃ (n : ℕ) (p : Fin n → V), LieOrbitRepresentatives R (A w) p) →
    (∀ i, Continuous (f i)) → (∀ i, MeasurableSet (U i)) →
    (∀ w i, w ∈ U i → f i w ∈ A w) →
    (∀ w z, z ∈ A w → ∃ i, w ∈ U i ∧ z ∈ orbit R (f i w)) →
    (∀ i j, MeasurableSet {w | w ∈ U i ∧ w ∈ U j ∧ f i w ∈ orbit R (f j w)}) →
    (∀ i, MeasurableSet {w | w ∈ U i ∧ x w ∈ orbit R (f i w)}) → OrbitPieces R A x

end Langlands.Endoscopy.Generic
