import Langlands.Stabilization.Descent.DescentGeometry

/-! # Twist cycles of the connected centralizer of the centre -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open Global GroupScheme GeometricCoefficients StableParameters TwistedElliptic GeometricRoot
open Endoscopy.Nonstandard Nonstandard

namespace DescentGeometry

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
  {P : A.Parameters} {p : Pair P.source} {G B : Pinned F} {T : Triple G B}

namespace Row

variable (W : Row P p T)

/-- Integral restricted root lattice of a set of absolute roots. -/
def lattice (S : Set W.frame.T.OrbitRoot) : Submodule ℤ (Ch W.frame.T.Usc) :=
  Submodule.span ℤ ((fun a : W.frame.T.OrbitRoot => a.toRoot.restricted) '' S)

/-- Roots of the connected centralizer of the full centre of `I(t)`. -/
def reduced : Set W.frame.T.OrbitRoot := {a | a.toRoot.restricted ∈ W.lattice W.first}

/-- Absolute components in the reduced system, before folding. -/
def IsFactor (S : Set W.frame.T.OrbitRoot) : Prop :=
  ∃ a ∈ W.reduced, S = {b | Relation.ReflTransGen
    (fun r s => r ∈ W.reduced ∧ s ∈ W.reduced ∧ W.cartan r s ≠ 0) a b}

def sweep (S : Set W.frame.T.OrbitRoot) : Set W.frame.T.OrbitRoot :=
  {a | ∃ b ∈ S, ∃ n : ℤ, (W.twist ^ n) b = a}

/-- The root sets of all twist cycles. -/
def cycles : Set (Set W.frame.T.OrbitRoot) := W.sweep '' {S | W.IsFactor S}

/-- Root count plus absolute semisimple rank. -/
def mass (S : Set W.frame.T.OrbitRoot) : ℕ :=
  Nat.card S + Module.finrank ℤ
    (Submodule.span ℤ ((fun a : W.frame.T.OrbitRoot => a.α) '' S))

/-- Number of factors in the orbit of `S` under the twist. -/
def factorPeriod (S : Set W.frame.T.OrbitRoot) : ℕ :=
  Function.minimalPeriod (fun U => W.twist '' U) S

/-- Partition, dimension and restriction identities before selecting a
component of the second diagram. -/
structure Partition : Prop where
  finite : Finite W.cycles
  partition : ∀ a, a ∈ W.reduced ↔ ∃! C : W.cycles, a ∈ C.val
  stable : ∀ (σ : DescentStrict.Gal F) C, C ∈ W.cycles → W.gal σ '' C ∈ W.cycles
  positive : ∀ C ∈ W.cycles, 0 < W.mass C
  invariant : ∀ (σ : DescentStrict.Gal F) C, C ∈ W.cycles → W.mass (W.gal σ '' C) = W.mass C
  total : ∀ [Fintype W.cycles], (∑ C : W.cycles, W.mass C.val) = W.mass W.reduced
  budget : W.mass W.reduced ≤ A.X.dimSC
  exhaust : W.mass W.reduced = A.X.dimSC → W.reduced = Set.univ
  twist : ∀ S, W.IsFactor S → W.IsFactor (W.twist '' S)
  gal : ∀ (σ : DescentStrict.Gal F) S, W.IsFactor S → W.IsFactor (W.gal σ '' S)
  period_pos : ∀ S, W.IsFactor S → 0 < W.factorPeriod S
  period : ∀ S, W.IsFactor S → ∀ n : ℕ, (W.twist ^ n) '' S = S ↔ W.factorPeriod S ∣ n
  weight : ∀ S, W.IsFactor S → W.mass (W.sweep S) = W.factorPeriod S * W.mass S
  generated : ∀ S, W.IsFactor S → W.lattice (W.first ∩ S) = W.lattice S

end Row
end DescentGeometry

open DescentGeometry

/-- The entire reduced system, with its Galois action and mass, before
the restriction to a nonconstant profile. -/
def DescentPartitionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
    {P : A.Parameters} {p : Pair P.source} {G B : Pinned F} {T : Triple G B}
    (W : Row P p T), W.Realized → W.Partition

end Langlands.Stabilization.Descent
