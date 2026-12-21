import Langlands.Endoscopy.Global.JointOrbital
import Langlands.Endoscopy.Global.OrbitalTensor

/-! # Ordinary tests and orbital families over a number field -/

noncomputable section

open Langlands.Global Langlands.Endoscopy.SimultaneousTransfer Langlands.RestrictedTensor
open scoped Classical

namespace Langlands.Endoscopy.Global

variable {F : Type} [Field F] [NumberField F]

/-- One joint factor at infinity and one factor for each finite place. -/
abbrev Block (F : Type) [Field F] [NumberField F] := Option (FinitePlace F)

/-- Group the infinite places at `none`. -/
def blocks (V : Finset (Place F)) : Finset (Block F) :=
  insert none (V.image (Sum.elim (fun _ => none) some))

@[simp] theorem none_mem_blocks (V : Finset (Place F)) : none ∈ blocks V :=
  Finset.mem_insert_self _ _

@[simp] theorem some_mem_blocks (V : Finset (Place F)) (p : FinitePlace F) :
    some p ∈ blocks V ↔ Sum.inr p ∈ V := by
  simp only [blocks, Finset.mem_insert, Option.some_ne_none, false_or, Finset.mem_image]
  constructor
  · rintro ⟨w | q, h, e⟩
    · contradiction
    · exact (Option.some.inj e) ▸ h
  · exact fun h => ⟨.inr p, h, rfl⟩

theorem blocks_mono {V W : Finset (Place F)} (h : V ⊆ W) : blocks V ⊆ blocks W := by
  rintro (_ | p) hp
  · exact none_mem_blocks W
  · exact (some_mem_blocks W p).mpr (h ((some_mem_blocks V p).mp hp))

/-- One local test datum at every place, before the choice of orbital measures. -/
abbrev PlaceTests (F : Type) [Field F] [NumberField F] := ∀ v : Place F, LocalTestData v

namespace PlaceTests

variable (A : PlaceTests F)

abbrev infinite : InfiniteData F := fun w => A (.inl w)

/-- Underlying test spaces grouped by block. -/
abbrev Local : Block F → Type
  | none => A.infinite.Test
  | some p => (A (.inr p)).Test

instance add (i : Block F) : AddCommGroup (A.Local i) := by
  cases i with
  | none => exact inferInstanceAs (AddCommGroup A.infinite.Test)
  | some p => exact inferInstanceAs (AddCommGroup (A (.inr p)).Test)

instance moduleTest (i : Block F) : Module ℂ (A.Local i) := by
  cases i with
  | none => exact inferInstanceAs (Module ℂ A.infinite.Test)
  | some p => exact inferInstanceAs (Module ℂ (A (.inr p)).Test)

abbrev Points : Block F → Type
  | none => A.infinite.Index
  | some p => (A (.inr p)).Index

/-- At good places use the normalized central extension of the hyperspecial unit. -/
structure Good (p : FinitePlace F) : Prop where
  single : Subsingleton (A (.inr p)).I
  hyperspecial : (A (.inr p)).Hyperspecial
  unramified : (A (.inr p)).Unramified
  openLevel : (A (.inr p)).OpenLevel

/-- Values at exceptional blocks are unused in the transition maps. -/
def unit : ∀ i, A.Local i
  | none => 0
  | some p => if h : A.Good p then (A (.inr p)).unitTest h.unramified h.openLevel else 0

theorem unit_spec {p : FinitePlace F} (hp : A.Good p) :
    (A (.inr p)).IsUnitTest (A.unit (some p)) := by
  rw [unit, dite_eq_left hp]
  exact (A (.inr p)).isUnitTest_unitTest hp.unramified hp.openLevel

/-- The tensor test spaces do not depend on any endoscopic datum or orbital measure. -/
abbrev At (V : Finset (Place F)) := Stage ℂ A.Local (blocks V)

abbrev Test (E : Finset (Place F)) := Space ℂ A.Local (blocks E) A.unit

/-- Local data for ordinary orbital integrals with joint integrability at infinity. -/
structure Source where
  atPlace : ∀ v, (A v).OrbitalInputs
  joint : InfiniteData.Integrals (A := A.infinite) (fun w => atPlace (.inl w))

/-- Local data for stable orbital integrals with joint integrability at infinity. -/
structure Target where
  atPlace : ∀ v, (A v).StableInputs
  joint : InfiniteData.Integrals (A := A.infinite) (fun w => (atPlace (.inl w)).toOrbitalInputs)

/-- Insert the specified orbital forms into the family with its reference tests. -/
def family (O : ∀ i, A.Points i → A.Local i →ₗ[ℂ] ℂ) : OrbitalFamily.{0,0,0} (Block F) where
  atPlace i := { Test := A.Local i, haar := measureFrame, Index := A.Points i, orbital := O i }
  unit := A.unit

variable {A}

/-- The source uses normalized ordinary integrals in each block. -/
def Source.orbital (a : A.Source) : ∀ i, A.Points i → A.Local i →ₗ[ℂ] ℂ
  | none => a.joint.orbital
  | some p => (a.atPlace (.inr p)).orbital

/-- The target uses normalized stable integrals in each block. -/
def Target.orbital (b : A.Target) : ∀ i, A.Points i → A.Local i →ₗ[ℂ] ℂ
  | none => InfiniteData.stable (A := A.infinite) (fun w => b.atPlace (.inl w)) b.joint
  | some p => (b.atPlace (.inr p)).orbital

abbrev Source.family (a : A.Source) := A.family a.orbital
abbrev Target.family (b : A.Target) := A.family b.orbital

/-- The single-place data at infinity also determine a product test. -/
def pure (f : ∀ v, (A v).Test) : ∀ i, A.Local i
  | none => A.infinite.pure (fun w => f (.inl w))
  | some p => f (.inr p)

/-- Assemble a stage from a product over all places by taking only its indicated factors. -/
def pureAt (V : Finset (Place F)) (f : ∀ v, (A v).Test) : A.At V :=
  PiTensorProduct.tprod ℂ (fun i : blocks V => pure f i.val)

/-- An unramified family with unit Haar volumes outside the exceptional set. -/
def Source.GoodOutside (a : A.Source) (E : Finset (Place F)) : Prop :=
  ∀ p, Sum.inr p ∉ E → A.Good p ∧ (a.atPlace (.inr p)).measures.VolumeOne

def Target.GoodOutside (b : A.Target) (E : Finset (Place F)) : Prop :=
  ∀ p, Sum.inr p ∉ E → A.Good p ∧ (b.atPlace (.inr p)).measures.VolumeOne

end PlaceTests
end Langlands.Endoscopy.Global
