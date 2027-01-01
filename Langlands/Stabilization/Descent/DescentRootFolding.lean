import Langlands.Stabilization.TwistedElliptic.CentralWeylReduction
import Langlands.Stabilization.TwistedElliptic.EndoscopicRootsSystems

/-! # Comparing the two signed root systems before passing to covers -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Descent

open GroupScheme TwistedElliptic GeometricRoot TwistedElliptic.EndoscopicTorus

namespace DescentGeometry

variable {F : Type} [Field F] {L : QuasiSplitChart F} {S : EndoscopicTorus L}

/-- A geometric parameter and a dual representative in one parent torus. -/
structure Fold (S : EndoscopicTorus L) where
  geom : S.Geom
  m : S.Target
  s : Multiplicative (Adelic.X S.R.Tsc) →* ℂˣ

namespace Fold

variable (D : Fold S)

def dualValue (a : S.OrbitRoot) : ℂˣ := D.s (ofAdd a.toRoot.corootSum)

def left : Set S.OrbitRoot :=
  {a | a.active D.m ∧ D.dualValue a ^ a.toRoot.scale = 1}

def right : Set S.OrbitRoot :=
  {a | D.dualValue a = a.toRoot.sign ∧ value a.endoPair.1 D.m = 1}

/-- A choice of lifts in the same orbit can use the same absolute root. -/
def Matched (a b : S.OrbitRoot) : Prop :=
  a = b ∨ (a.toRoot.Short ∧ b.toRoot.Long ∧
    b.toRoot.restricted = a.toRoot.restricted + a.toRoot.restricted) ∨
    (a.toRoot.Long ∧ b.toRoot.Short ∧
    a.toRoot.restricted = b.toRoot.restricted + b.toRoot.restricted)

def multiplier (a b : S.OrbitRoot) : ℕ := a.toRoot.period * b.toRoot.scale

/-- Projection of the fixed cocharacters through the ambient torus. -/
def project (S : EndoscopicTorus L) : Adelic.X S.Usc →ₗ[ℤ] Adelic.X S.coinv :=
  (toCoinvX (T := S)).comp (toTorusX (T := S))

/-- The dual map on integral characters. -/
def restrict (S : EndoscopicTorus L) : Ch S.coinv →ₗ[ℤ] Ch S.Usc :=
  (resChLin (T := S)).comp (fromCoinv (T := S))

variable [CharZero F]

def index : D.geom.J ≃ S.OrbitRoot where
  toFun := D.geom.orbitOf
  invFun a := D.geom.idx a.toRoot
  left_inv := D.geom.idx_orbitOf
  right_inv := D.geom.orbitOf_idx

def twist : Equiv.Perm S.OrbitRoot := (D.index.symm.trans D.geom.σ).trans D.index

def Orbit (a b : S.OrbitRoot) : Prop := ∃ n : ℤ, (D.twist ^ n) a = b

def cartan (a b : S.OrbitRoot) : ℤ :=
  latticePairing (geometric S.R.T) a.α (b.dual ≫ geomTorusMap S.R.r)

/-- The root and coroot calculations on the two tori, with no choice of
simple roots or preference among representatives of an orbit. -/
structure Laws : Prop where
  pre : ∀ a b : S.OrbitRoot, a.prePair = b.prePair ↔ D.Orbit a b
  endo : ∀ a b : S.OrbitRoot, a.endoPair = b.endoPair ↔ D.Orbit a b
  stable : ∀ a b, D.Orbit a b → (a ∈ D.left ↔ b ∈ D.left) ∧
    (a ∈ D.right ↔ b ∈ D.right) ∧ a.toRoot.period = b.toRoot.period ∧
    a.toRoot.scale = b.toRoot.scale
  forward : ∀ a ∈ D.left, ∃ b ∈ D.right, Matched a b
  backward : ∀ b ∈ D.right, ∃ a ∈ D.left, Matched a b
  unique : ∀ a ∈ D.left, ∀ b ∈ D.right, Matched a b →
    ∀ a' ∈ D.left, ∀ b' ∈ D.right, Matched a' b' → (D.Orbit a a' ↔ D.Orbit b b')
  compare : ∀ a ∈ D.left, ∀ b ∈ D.right, Matched a b →
    0 < multiplier a b ∧ project S a.prePair.2 = multiplier a b • b.endoPair.2 ∧
      restrict S b.endoPair.1 = multiplier a b • a.prePair.1
  sum : ∀ a b : S.OrbitRoot,
    latticePairing (geometric S.Usc) a.prePair.1 b.prePair.2 =
      (b.toRoot.scale : ℤ) * ∑ n ∈ Finset.range b.toRoot.period, cartan a ((D.twist ^ n) b)

end Fold
end DescentGeometry

/-- The integral comparison for the order of systems in MW III.6.1. -/
def DescentRootFoldingStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {L : QuasiSplitChart F} {S : EndoscopicTorus L}
    (D : DescentGeometry.Fold S), D.Laws

end Langlands.Stabilization.Descent
