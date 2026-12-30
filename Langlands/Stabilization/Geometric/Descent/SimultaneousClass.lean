import Langlands.Stabilization.Geometric.Descent.PairTranslation
import Langlands.Stabilization.Geometric.Descent.RawProjection
import Langlands.Stabilization.Geometric.Descent.RationalComponentRatioProof

/-! # Simultaneous rational classes in central projection -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G}

/-- Rational equivalence of pairs modulo the central units at the specified levels. -/
abbrev SimultaneousClass (q : GlobalCentralExtension G Q) (S : Finset (Place F))
    (K : ∀ i, Levels (G.component i).G) :=
  Quotient (SameRationalClass.setoid q S K rationalComponentRatio)

namespace SimultaneousClass

def ofPair (q : GlobalCentralExtension G Q) (S : Finset (Place F))
    (K : ∀ i, Levels (G.component i).G) (a : RationalPairs G) : SimultaneousClass q S K :=
  Quotient.mk _ a

theorem ofPair_eq_iff {a b : RationalPairs G} :
    ofPair q S K a = ofPair q S K b ↔ SameRationalClass q S K a b :=
  ⟨Quotient.exact, fun h => by apply Quotient.sound; exact h⟩

/-- The rational semisimple class after passage to the quotient group. -/
def project : SimultaneousClass q S K → RationalClasses Q.toMultipleGroup :=
  Quotient.lift (RationalPairs.project q) (fun _ _ h => SameRationalClass.project_eq h)

/-- The order of the stabilizer among central units, including the local unipotent test. -/
def unitOrder : SimultaneousClass q S K → ℕ :=
  Quotient.lift (fun a : RationalPairs G => Nat.card (a.2.2.unitStabilizer S q.kernel (K a.1)))
    (fun _ _ h => congrArg (fun U : Set (rationalPoints q.kernel.Z.toGrp) => Nat.card ↥U)
      (SameRationalClass.unitStabilizer_eq h rationalComponentRatio))

theorem unitOrder_ne_zero (c : SimultaneousClass q S K) : (c.unitOrder : ℂ) ≠ 0 := by
  induction c using Quotient.inductionOn with
  | _ a => exact a.2.2.unitStabilizer_ne_zero rationalComponentRatio q S (K a.1)

/-- Classes admitting a rational representative of the label meeting the outside levels.
This includes classes at which the semisimple weight vanishes. -/
def atLabel (q : GlobalCentralExtension G Q) {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} (e : A.Γ)
    (K : ∀ i, Levels (G.component i).G) : Set (SimultaneousClass q S K) :=
  {c | ∃ p : RationalOrbit χ S, A.orbital p.orbitalClass = e ∧ p.pair.Meets S (K p.i) ∧
    ofPair q S K ⟨p.i, p.s, p.pair⟩ = c}

def ofRow (y : InvariantRow A) (he : y.label = e) (hm : y.rep.pair.Meets S (K y.rep.i)) :
    ↥(atLabel q e K) := ⟨ofPair q S K y.key, y.rep, he, hm, rfl⟩

/-- A finite expansion enumerates precisely the classes over its label. -/
def enumeration (Y : InvariantExpansion (q := q) A e K) : Y.I ≃ ↥(atLabel q e K) :=
  Equiv.ofBijective (fun j => ofRow (Y.row j) (Y.label j) (Y.meets j)) (by
    constructor
    · intro j k h
      exact Y.unique j k (ofPair_eq_iff.mp (congrArg Subtype.val h))
    · rintro ⟨_, p, he, hm, rfl⟩
      obtain ⟨j, hj⟩ := Y.covers p he hm
      exact ⟨j, Subtype.ext (ofPair_eq_iff.mpr hj)⟩)

theorem finite_of_expansion (Y : InvariantExpansion (q := q) A e K) : (atLabel q e K).Finite :=
  (enumeration Y).finite_iff.mp inferInstance

/-- The analytic input needed to fill a class with an orbital measure and ratio.
The raw field of the witness is immaterial. -/
def Measured (q : GlobalCentralExtension G Q) {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} (e : A.Γ)
    (K : ∀ i, Levels (G.component i).G) : Prop :=
  ∀ c : ↥(atLabel q e K), ∃ y : InvariantRow A, y.label = e ∧ y.rep.pair.Meets S (K y.rep.i) ∧
    ofPair q S K y.key = c.val

theorem measured_of_expansion (Y : InvariantExpansion (q := q) A e K) : Measured q e K := by
  intro c
  obtain ⟨j, rfl⟩ := (enumeration Y).surjective c
  exact ⟨_, Y.label j, Y.meets j, rfl⟩

/-- Finiteness and measured representatives suffice to build an expansion
with any prescribed raw scalar at each measured representative. -/
theorem exists_expansion (hf : (atLabel q e K).Finite) (hm : Measured q e K)
    (a : RawInvariant χ S) : ∃ Y : InvariantExpansion A e K, ∀ j, a.Realized (Y.row j) := by
  let := hf.fintype
  choose y he hl hy using hm
  let Y : InvariantExpansion A e K := {
    I := ↥(atLabel q e K)
    row c := { y c with raw := a (y c).rep (y c).measure }
    label := he
    meets := hl
    unique := by
      intro c d h
      exact Subtype.ext ((hy c).symm.trans ((ofPair_eq_iff.mpr h).trans (hy d)))
    covers := by
      intro p hp hK
      let c : ↥(atLabel q e K) := ⟨_, p, hp, hK, rfl⟩
      exact ⟨c, ofPair_eq_iff.mp (hy c)⟩ }
  exact ⟨Y, fun _ => rfl⟩

end SimultaneousClass
end Langlands.Stabilization.Geometric.Descent
