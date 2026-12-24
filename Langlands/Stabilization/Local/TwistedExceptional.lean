import Langlands.Stabilization.Local.TwistedRows
import Langlands.GroupScheme.Rational.QuasiSplitCompatiblePinning
import Langlands.GroupScheme.SimplyConnected.Basic
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

/-! # The exceptional test space for the nonarchimedean local map -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.Weighted Classical
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] MW.geometricAffine

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F}

abbrev Pin (X : SourceSpace F) := GaloisCompatiblePinningData F (AlgebraicClosure F) X.G

/-- The adjoint action is the pinned lift, with no inner correction. -/
def FixedPin (η : rationalPoints X.G) (P : Pin X) (a : P.pinning.basedRootDatumAut) : Prop :=
  (GroupScheme.baseChange (toAlgebraicClosure F)).mapIso (adjointAt X.α η) =
    (P.pinning.basedRootDatumAutLift a).asIso

def thetaF (X : SourceSpace F) : Set (rationalPoints X.G) :=
  {η | TwistedSemisimple X.α η ∧ ∃ P : Pin X, ∃ a, FixedPin η P a}

/-- Cartan blocks and pinned action in restriction-of-scalars coordinates.
Galois permutes the blocks transitively without changing their labels. -/
def Blocks (P : Pin X) (a : P.pinning.basedRootDatumAut) {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) : Prop :=
  ∃ (r : ℕ) (_ : 0 < r) (e : Fin r × Fin n ≃ P.pinning.base.support)
    (b : Equiv.Perm (Fin n)),
    orderOf b = k ∧
    (∀ i j u v, P.pinning.rootDatum.pairing (e (i,u)).val (e (j,v)).val =
      if i = j then C u v else 0) ∧
    (∀ σ, ∃ π : Equiv.Perm (Fin r), ∀ i u, P.action σ (e (i,u)) = e (π i,u)) ∧
    (∀ i j, ∃ σ, ∀ u, P.action σ (e (i,u)) = e (j,u)) ∧
    ∀ i u, a.val.indexEquiv (e (i,u)).val = (e (i,b u)).val

/-- The overlaps at rank three are included in the odd A family. -/
def SpecialDiagram (P : Pin X) (a : P.pinning.basedRootDatumAut) : Prop :=
  (∃ n : ℕ, 4 ≤ n ∧ Blocks P a (CartanMatrix.D n) 2) ∨
  (∃ n : ℕ, 2 ≤ n ∧ Blocks P a (CartanMatrix.A (2 * n - 1)) 2) ∨
  Blocks P a (CartanMatrix.E 6) 2 ∨ Blocks P a (CartanMatrix.D 4) 3

/-- The particular triplets of III.6.2, in pinned root data at a rational origin. -/
def Special (t : LocalTriplet X) : Prop :=
  IsSimplyConnected X.G ∧ t.triplet.a = 1 ∧
    ∃ η : rationalPoints X.G, TwistedSemisimple X.α η ∧
      ∃ (P : Pin X) (a : P.pinning.basedRootDatumAut), FixedPin η P a ∧ SpecialDiagram P a

variable {Z : Type*} [TopologicalSpace Z]

/-- Equality of labels detects geometric conjugacy at exceptional semisimple points.
This condition places no restriction on the topology of the label space. -/
def SeparatesTheta (X : SourceSpace F) (q : rationalPoints X.G → Z) : Prop :=
  ∀ η ∈ thetaF X, ∀ s, TwistedSemisimple X.α s →
    (q s = q η ↔ geometricConjugate X.α η s)

def exceptional (t : LocalTriplet X) (q : rationalPoints X.G → Z) : Set Z :=
  if Special t then q '' thetaF X else ∅

def tests (t : LocalTriplet X) (q : rationalPoints X.G → Z) : Submodule ℂ X.tests.Q :=
  Epsilon.tests00 X.tests (fun p => q p.val) (exceptional t q)

universe z

def TwistedExceptionalStatement : Prop :=
  Epsilon.ExceptionalStatement.{0,0,z} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F}
    (t : LocalTriplet X) {Z : Type z} [TopologicalSpace Z] (q : rationalPoints X.G → Z),
    (¬ Special t → tests t q = ⊤) ∧
    (Special t → SeparatesTheta X q → ∀ f : X.tests.Q, f ∈ tests t q ↔
      ∀ s, TwistedSemisimple X.α s → (∃ η ∈ thetaF X, geometricConjugate X.α η s) →
        ∀ δ ∈ supportedOn X.tests (fun p => q p.val) {q s}, δ f = 0)

end Langlands.Stabilization.Local.Twisted
