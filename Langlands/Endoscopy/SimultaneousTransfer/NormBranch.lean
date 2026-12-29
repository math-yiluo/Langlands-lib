import Langlands.Endoscopy.SimultaneousTransfer.NormReindex
import Langlands.Endoscopy.SimultaneousTransfer.NormTrack

/-! # Matching branches from one section of a norm chart -/
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme QuotientIntegration HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}
  {T : Type v}

namespace LocalMatching
variable (A : LocalMatching X Y) (a : T) (point : T → A.N.rows Y.E)
  (P : A.N.rows Y.E → Regular X.α)

/-- All rational classes enumerated relative to one distinguished match in each row. -/
structure NormEnumeration where
  common : ∀ t, A.N.SameConjugators (Y.E.project (point a).val.val)
    (Y.E.project (point t).val.val) (P (point a)).val (P (point t)).val
  R : ∀ d : A.N.rows Y.E, A.N.Representatives Y.E d.val
  index : ∀ t, ↥(R (point a)).reps ≃ ↥(R (point t)).reps
  joint : ∀ t j, jointConjugate X.α (P (point a)).val (P (point t)).val j.val.val
    (index t j).val.val

namespace NormEnumeration

theorem nonempty [CharZero F] (h : ∀ t, A.N.SameConjugators (Y.E.project (point a).val.val)
    (Y.E.project (point t).val.val) (P (point a)).val (P (point t)).val) :
    Nonempty (A.NormEnumeration a point P) := by
  obtain ⟨R, hR⟩ := NormData.SameConjugators.reindexRows A.reps (point a) P
  choose u hu using fun t => hR (point t) (h t)
  exact ⟨⟨h, R, u, hu⟩⟩

variable {A a point P} (B : A.NormEnumeration a point P)

abbrev track (j : ↥(B.R (point a)).reps) (t : T) := (B.index t j).val

theorem center (j : ↥(B.R (point a)).reps) : B.track j a = j.val := by
  obtain ⟨_, h₁, h₂⟩ := B.joint a j
  exact Subtype.ext (StableRepresentatives.ext_injective (h₂.symm.trans h₁))

theorem diagrams (j : ↥(B.R (point a)).reps) (t : T) :
    A.N.SameConjugators (Y.E.project (point t).val.val) (Y.E.project (point a).val.val)
      (B.track j t).val (B.track j a).val := by
  rw [B.center]
  exact ((B.common t).move (B.joint t j)).symm

/-- The orbit map in the family, with the full centralizer at the base point. -/
def orbit (j : ↥(B.R (point a)).reps)
    (z : T × LeftQuotient ((rationalTwist X.α).centralizer (B.track j a).val)) :=
  (z.1, cosetOrbit (rationalTwist X.α) (B.track j z.1).val
    ((B.diagrams j z.1).centralizer (X.D.model (B.track j z.1)) (X.D.model (B.track j a))).ge z.2)

variable [TopologicalSpace T]

theorem normTrack (j : ↥(B.R (point a)).reps) (h : IsProperMap (B.orbit j)) :
    A.NormTrack (fun t => (point t).val) (B.track j) a where
  common := B.diagrams j
  proper := h

/-- Construct a branch from properness and relative factor variation on the transported tracks. -/
def branch [CharZero F] [LocallyCompactSpace T]
    (continuous : ContinuousAt (fun t => (point t).val) a)
    (proper : ∀ j, IsProperMap (B.orbit j))
    (variation : ∀ j, Nonempty (A.A.relative.Variation (B.normTrack j (proper j)).pair a)) :
    A.Branch a :=
  A.branchOfVariation a point continuous B.R B.track B.center
    (Eventually.of_forall fun t => ⟨B.index t, fun _ => rfl⟩)
    (fun j => ⟨(B.normTrack j (proper j)).pair, Eventually.of_forall fun _ => rfl, variation j⟩)
    (fun j => (B.normTrack j (proper j)).fullTrack)

end NormEnumeration

variable [TopologicalSpace T]

/-- A neighborhood containing only rows without rational matches needs no factor or orbit data. -/
def branchOfEmpty (continuous : ContinuousAt (fun t => (point t).val) a)
    (empty : ∀ᶠ t in 𝓝 a, ¬ (A.N.locus Y.E (point t).val).Nonempty) : A.Branch a := by
  have none : ∀ᶠ t in 𝓝 a, IsEmpty ↥(A.reps (point t)).reps := by
    filter_upwards [empty] with t ht
    exact ⟨fun j => ht ⟨_, (A.reps (point t)).classes.mem j⟩⟩
  letI := none.self_of_nhds
  refine { point, continuous, R := A.reps, track := fun j => isEmptyElim j,
           center := fun j => isEmptyElim j, enumerate := ?_,
           factors := fun j => isEmptyElim j, orbital := fun j => isEmptyElim j }
  filter_upwards [none] with t ht
  exact ⟨Equiv.equivOfIsEmpty _ _, fun j => isEmptyElim j⟩

end LocalMatching
end Langlands.Endoscopy.SimultaneousTransfer
