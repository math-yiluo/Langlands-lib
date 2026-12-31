import Langlands.Stabilization.Descent.DescentRank
import Langlands.Stabilization.Descent.ExceptionalParameters
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic

/-! # Galois degrees, twist cycles and strict induction in MW VII.5.9 -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped Classical Pointwise CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open Global StableParameters GeometricCoefficients Endoscopy.Nonstandard
open Nonstandard Nonstandard.Bound DescentRank

namespace DescentStrict

abbrev Gal (F : Type) [Field F] := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F

variable {F : Type} [Field F] {B : Pinned F}

@[instance_reducible] def rootAction (B : Pinned F) : MulAction (Gal F) B.datum.I where
  smul σ a := (B.pin.galoisAction σ).indexEquiv a
  one_smul a := by
    change (B.pin.galoisAction 1).indexEquiv a = a
    rw [map_one]
    rfl
  mul_smul σ τ a := by
    change (B.pin.galoisAction (σ * τ)).indexEquiv a =
      (B.pin.galoisAction σ).indexEquiv ((B.pin.galoisAction τ).indexEquiv a)
    rw [map_mul]
    rfl

/-- Stabilizer of the whole connected simple diagram containing `i`. -/
def fixer (i : Vertex B) : Subgroup (Gal F) :=
  letI := rootAction B
  MulAction.stabilizer (Gal F) ((fun j : Vertex B => j.val) '' component i)

/-- A reduction to a simple factor, for one component of the nonstandard pair.
`Ω` indexes the twist cycles after the centralizer reduction. `mass` counts
the dimension of a cycle, including its length. -/
structure Reduction (i : Vertex B) where
  Ω : Type
  [finite : Fintype Ω]
  [action : MulAction (Gal F) Ω]
  mass : Ω → ℕ
  positive : ∀ a, 0 < mass a
  invariant : ∀ (σ : Gal F) a, mass (σ • a) = mass a
  cycle : Ω
  host : Shape
  period : ℕ
  period_pos : 0 < period
  weight : mass cycle = period * host.dim
  respects : fixer i ≤ MulAction.stabilizer (Gal F) cycle

attribute [instance] Reduction.finite Reduction.action

namespace Reduction

variable {i : Vertex B} (R : Reduction i)

def copies : ℕ := (fixer i).relIndex (MulAction.stabilizer (Gal F) R.cycle)

def total : ℕ := ∑ a, R.mass a

def Saturated (k : Kind) (n : ℕ) : Prop :=
  R.total = n ∧ (∀ a, a ∈ MulAction.orbit (Gal F) R.cycle) ∧
  R.period = 1 ∧ fixer i = MulAction.stabilizer (Gal F) R.cycle ∧ Full k R.host

end Reduction

variable [NumberField F] {V : Finset (Place F)} {A : Input F V} {G : Pinned F}

/-- The pinned model of a full folding before the rank and diagram check. -/
def Folding (X : Triplet F) (H : Shape) : Prop :=
  X.a = 1 ∧ ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : FiniteDimensional F E)
    (D : GroupScheme (Spec (CommRingCat.of E))) (_ : IsAffineHom D.X.hom)
    (_ : IsAffine D.X.left) (_ : LocallyOfFiniteType D.X.hom)
    (_ : GroupScheme.IsSimplyConnected D) (p : GroupScheme.SplitPinning D) (θ : p.Iso p)
    (e : X.group.G ≅ GroupScheme.AffineWeil.groupScheme F E D)
    (a : GroupScheme.rationalPoints X.group.G),
    (match H with
    | .evenA m => Triplet.HasDiagram p (CartanMatrix.A (2*m)) ∧ orderOf θ.indexEquiv = 2
    | .oddA m => Triplet.HasDiagram p (CartanMatrix.A (2*m-1)) ∧ orderOf θ.indexEquiv = 2
    | .orthogonal m => Triplet.HasDiagram p (CartanMatrix.D m) ∧ orderOf θ.indexEquiv = 2
    | .exceptional => Triplet.HasDiagram p (CartanMatrix.E 6) ∧ orderOf θ.indexEquiv = 2
    | .triality => Triplet.HasDiagram p (CartanMatrix.D 4) ∧ orderOf θ.indexEquiv = 3) ∧
    (X.twist ≪≫ X.group.G.innerIso a) ≪≫ e = e ≪≫ GroupScheme.AffineWeil.mapIso F E θ.groupIso

/-- The torus coordinate is central modulo `(1-θ)T`. -/
def Marked {C : Coordinates F} (p : Pair C) : Prop :=
  ∃ (e : C.E) (z : C.Z) (t : C.T), p.mu = C.present (z.val * (t / C.theta t)) e

/-- Subsystem data for each nonconstant scale profile. The two geometric
identifications are required only for full configurations. -/
def Geometry (P : A.Parameters) (p : Pair P.source) (T : Triple G B) : Prop :=
  (A.X.Particular → FullCentre P.source) ∧
  ∀ i : Vertex B, ∃ k : Kind, Profile (scales T i) k ∧
    (k.cost = 0 ∨ ∃ R : Reduction i, Fits k R.host R.copies ∧ R.total ≤ A.X.dimSC ∧
      (R.Saturated k A.X.dimSC → Folding A.X R.host ∧ Marked p))

end DescentStrict

open DescentStrict

def DescentStrictStatement : Prop :=
  DescentRankStatement → NonstandardBoundStatement →
  (∀ {F : Type} [Field F] {B : Pinned F} {i : Vertex B} (R : Reduction i)
    {k : Kind} {n : ℕ}, Fits k R.host R.copies → R.total ≤ n →
    degree i * k.cost ≤ n ∧ (degree i * k.cost = n ↔ R.Saturated k n)) ∧
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
    (P : A.Parameters) (p : Pair P.source) {G B : Pinned F} (T : Triple G B),
    Geometry P p T → inductionBound T ≤ A.X.dimSC ∧
    (0 < A.X.dimSC → p.classOf ∉ P.exceptional → inductionBound T < A.X.dimSC)

end Langlands.Stabilization.Descent
