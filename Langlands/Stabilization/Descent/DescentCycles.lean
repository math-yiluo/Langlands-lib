import Langlands.Stabilization.Descent.DescentCopies
import Langlands.Stabilization.Descent.DescentPartition
import Langlands.Stabilization.Descent.DescentShape

/-! # Absolute factors in the centralizer reduction of MW III.6.1 -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open Global GroupScheme GeometricCoefficients StableParameters TwistedElliptic GeometricRoot
open Endoscopy.Nonstandard Nonstandard Nonstandard.Bound DescentRank DescentStrict

namespace DescentGeometry

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
  {P : A.Parameters} {p : Pair P.source} {G B : Pinned F} {T : Triple G B}

/-- One factor, its simple roots and first return, and the actual lifts
of the relative orbit of the second diagram component. -/
structure Cycle (W : Row P p T) (i : Vertex B) where
  R : Reduction i
  roots : R.Ω → Set W.frame.T.OrbitRoot
  factor : Set W.frame.T.OrbitRoot
  base : Set W.frame.T.OrbitRoot
  turn : Equiv.Perm factor
  simple : Equiv.Perm base
  datum : RootDatum factor (Ch W.frame.T.R.T) (Adelic.X W.frame.T.R.T)
  basis : datum.Base
  copies : Copies T R
  lift : Fin R.copies → component i → factor

namespace Cycle

variable {W : Row P p T} {i : Vertex B} (D : Cycle W i)

/-- Orbit length under the first return, measured in complete turns. -/
def length (a : D.factor) : ℕ := Function.minimalPeriod (fun b => D.turn b) a

/-- Geometric realization of the data of `Reduction` and its relative copies. -/
structure Valid : Prop where
  cycles : Set.BijOn D.roots Set.univ W.cycles
  partition : ∀ a, a ∈ W.reduced ↔ ∃! u, a ∈ D.roots u
  gal : ∀ (σ : DescentStrict.Gal F) u, D.roots (σ • u) = W.gal σ '' D.roots u
  mass : ∀ u, D.R.mass u = W.mass (D.roots u)
  total : D.R.total = W.mass W.reduced
  budget : D.R.total ≤ A.X.dimSC
  exhaust : D.R.total = A.X.dimSC → W.reduced = Set.univ
  factor : W.IsFactor D.factor
  cycle : D.roots D.R.cycle = W.sweep D.factor
  period : ∀ n : ℕ, (W.twist ^ n) '' D.factor = D.factor ↔ D.R.period ∣ n
  dim : Nat.card D.factor + Nat.card D.base = D.R.host.dim
  reduced : D.datum.IsReduced
  ambientPairing : D.datum.toLinearMap = latticePairing (geometric W.frame.T.R.T)
  root : ∀ a : D.factor, D.datum.root a = a.val.α
  coroot : ∀ a : D.factor, D.datum.coroot a = a.val.dual ≫ geomTorusMap W.frame.T.R.r
  cartan : ∀ a b : D.factor, D.datum.pairing a b = W.cartan a.val b.val
  basis : D.base = (fun a : D.factor => a.val) '' (D.basis.support : Set D.factor)
  simple : W.reduced = Set.univ → D.base = W.simple ∩ D.factor
  turn : ∀ a, (D.turn a).val = (W.twist ^ D.R.period) a.val
  based : ∀ a, (D.simple a).val = (W.twist ^ D.R.period) a.val
  preserves : ∀ a b, W.cartan (D.turn a).val (D.turn b).val = W.cartan a.val b.val
  nontrivial : D.simple ≠ 1
  order : orderOf D.turn = orderOf D.simple
  shape : HasShape (fun a b : D.base => W.cartan a.val b.val) (orderOf D.simple) D.R.host
  length : ∀ a : D.factor, a.val.toRoot.period = D.R.period * D.length a
  generated : W.lattice (W.first ∩ D.factor) = W.lattice D.factor
  support : W.support i ⊆ D.roots D.R.cycle
  signed : ∀ j ∈ signedComponent i, W.ambient j ∈ D.roots D.R.cycle
  active : ∀ d j, (D.lift d j).val ∈ W.first
  lift : ∀ d j, ∃ n : ℤ, (W.twist ^ n) (W.ambient (D.copies.index d j)) = (D.lift d j).val
  scale : ∀ d j, scales T i j = ((D.R.period * D.length (D.lift d j) : ℕ) : ℚ) *
    (W.partner (D.copies.index d j)).toRoot.scale
  pairing : ∀ d e (j k : component i),
    G.datum.datum.pairing (T.τ (D.copies.index d j)) (T.τ (D.copies.index e k)) =
      ((D.lift e k).val.toRoot.scale : ℤ) * ∑ r ∈ Finset.range (D.length (D.lift e k)),
        W.cartan (D.lift d j).val ((D.turn ^ r) (D.lift e k)).val
  rank : D.R.copies * Nat.card (component i) ≤ Module.finrank ℤ (W.lattice D.factor)
  stabilizer : ∀ {k}, D.R.Saturated k A.X.dimSC → ∀ σ,
    σ ∈ fixer i ↔ W.gal σ '' D.factor = D.factor
  transitive : ∀ {k}, D.R.Saturated k A.X.dimSC → ∀ a, ∃ σ, a ∈ W.gal σ '' D.factor

end Cycle
end DescentGeometry

open DescentGeometry

/-- Ambient cycles and the selected factor for a positive-cost component. -/
def DescentCyclesStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
    {P : A.Parameters} {p : Pair P.source} {G B : Pinned F} {T : Triple G B}
    (W : Row P p T), W.Realized → ∀ (i : Vertex B) (k : Kind),
      Profile (scales T i) k → 0 < k.cost → ∃ D : Cycle W i, D.Valid

end Langlands.Stabilization.Descent
