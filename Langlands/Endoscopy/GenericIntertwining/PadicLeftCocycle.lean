import Langlands.Endoscopy.GenericIntertwining.LeftCocycleFromFactors
import Langlands.Endoscopy.GenericIntertwining.ExtensionLambda
import Langlands.Endoscopy.GenericIntertwining.WeilDeligneProduct
import Langlands.Endoscopy.GenericIntertwining.LeviDeterminant

/-! # Normalized left translation with p-adic local factors -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureSpectral
open LocalFactor.CommonClosureWeilDeligne LocalFactor.NonabelianSystem VirtualRepresentation
open LiftScalar Aubert.General

universe u v i r t x g d

namespace PadicLift

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)
  (ψ : AdditiveCharacter F E)

/-- A finite extension of the ground field with the measure for its trace character. -/
structure FieldData where
  L : Extension F
  le : E.field ≤ L.field
  measure : SelfDualMeasure F L (traceCharacter F E L le ψ)

/-- Relative rank one. In the unitary case the nontrivial character has
kernel precisely the Weil subgroup of the upper field and order two. -/
inductive RootData where
  | sl (A : FieldData F E ψ)
  | su (A B : FieldData F E ψ) (le : A.L.field ≤ B.L.field)
      (η : weilSubgroup F A.L →ₜ* ℂˣ) (hne : η ≠ 1) (hsq : η ^ 2 = 1)
      (kernel : ∀ w, η w = 1 ↔ w.val ∈ weilSubgroup F B.L)

variable {F E ψ}

/-- Pinned action on all the absolute root lines over a reduced root,
including the double root in the unitary case. -/
def RootData.pinned : RootData F E ψ → Virtual.{u,v} F E
  | .sl A => induce F E A.L A.le (trivialLine F A.L)
  | .su A _ _ η _ _ _ =>
      let s := induce F E A.L A.le (ExactGrothendieckGroup.characterClass η)
      induce F E A.L A.le (trivialLine F A.L) + s + s

variable (e : ReciprocityFamily F) (ε : Assignment.{u,v} F) (hε : IsSystem F e ε)
  (μ : SelfDualMeasure F E ψ)

/-- The two extension constants in the unitary case are both relative to `E`. -/
def RootData.toRank : RootData F E ψ → RankOne (Virtual.{u,v} F E)
  | .sl A => .sl (induce F E A.L A.le (trivialLine F A.L))
      (extensionLambda F e ε hε E A.L A.le ψ μ A.measure)
  | .su A B _ η _ _ _ => .su (induce F E A.L A.le (trivialLine F A.L))
      (induce F E A.L A.le (ExactGrothendieckGroup.characterClass η))
      (extensionLambda F e ε hε E A.L A.le ψ μ A.measure)
      (extensionLambda F e ε hε E B.L B.le ψ μ B.measure)

variable (F E ψ) (I : Type i) (R : Type r) [AddCommGroup I] [DecidableEq I]
  [AddCommGroup R] [DecidableEq R]

/-- First-source weights and roots with their local data. -/
structure Family where
  dual : Path I
  reduced : Path R
  pair : I → Pair.{u,v} F E
  cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous
  opposite : ∀ β ∈ dual.returning,
    Nonempty (WeilDeligneRepresentation.Equiv (pair β).dual (pair (-β)))
  root : R → RootData F E ψ
  even : ∀ a ∈ reduced.returning, root (-a) = root a

variable {F E ψ I R}

/-- Evaluate the dual weights with monodromy at the central point and
the reduced roots by extension constants. -/
def Family.factors (A : Family.{u,v} F E ψ I R) (Φ : GeometricFrobenius F E) :
    Factors I R (Virtual.{u,v} F E) where
  dual := A.dual
  reduced := A.reduced
  epsilon β := conditionalEpsilonValue F e ε hε E ψ μ.val (A.pair β) (A.cont β) Φ (1/2)
  rank a := (A.root a).toRank e ε hε μ

variable {T : Type t} [AddCommGroup T]

/-- Realize the parameter at `w` as the product of the Levi action and
the transported pinned action on each weight space. -/
def LeviPart (w : weilSubgroup F E) (A : Pair.{u,v} F E)
    (P : FiniteRepresentation.{0,u,max u v} ℂ (weilSubgroup F E))
    (torus : T →+ Additive ℂˣ) (s : Finset T) : Prop :=
  LiftScalar.LeviPart (A.representation w) (P.representation w) torus s

variable (T) (X : Type x) [AddCommGroup X]

/-- Geometric and representation-theoretic input. `piece` records a common
refinement of the two decompositions of the pinned Weil representation. -/
structure Action (A : Family.{u,v} F E ψ I R) (w : weilSubgroup F E) where
  embed : X →+ T
  inj : Function.Injective embed
  x : X
  coroots : Finset T
  lift : embed x = ∑ α ∈ coroots, α
  restrict : T → I
  maps : ∀ α ∈ coroots, restrict α ∈ A.dual.returning
  weight : I → X
  weights : ∀ β ∈ A.dual.returning,
    embed (weight β) = ∑ α ∈ coroots.filter (fun α => restrict α = β), α
  torus : T →+ Additive ℂˣ
  pinned : I → FiniteRepresentation.{0,u,max u v} ℂ (weilSubgroup F E)
  cont : ∀ β, (pinned β).IsContinuous
  levi : ∀ β ∈ A.dual.returning, LeviPart w (A.pair β) (pinned β) torus
    (coroots.filter (fun α => restrict α = β))
  piece : I → R → Virtual.{u,v} F E
  rows : ∀ β ∈ A.dual.returning,
    ExactGrothendieckGroup.ofRepresentation (ContinuousPredicate F E) ⟨pinned β, cont β⟩ =
      ∑ a ∈ A.reduced.returning, piece β a
  cols : ∀ a ∈ A.reduced.returning, (A.root a).pinned = ∑ β ∈ A.dual.returning, piece β a

end PadicLift

open PadicLift

/-- Conditional left cocycle with p-adic epsilon and extension factors. -/
def PadicLeftCocycleStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (e : ReciprocityFamily F)
    (ε : Assignment.{u,v} F) (hε : IsSystem F e ε) (E : Extension F)
    (ψ : AdditiveCharacter F E) (μ : SelfDualMeasure F E ψ)
    (w : weilSubgroup F E), reciprocityUnits F e E w = -1 →
    ∀ (Φ : GeometricFrobenius F E) {I : Type i} {R : Type r} {T : Type t} {X : Type x}
      [AddCommGroup I] [DecidableEq I] [AddCommGroup R] [DecidableEq R]
      [AddCommGroup T] [AddCommGroup X]
      (A : Family.{u,v} F E ψ I R) (C : PadicLift.Action T X A w)
      {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
      [NonarchimedeanGroup G] {D D' D'' : Parabolic G}
      {a : Lift D D'} {b : Lift D' D''} {c : Lift D D''} (q : LiftProduct a b c)
      {Q : LeviParabolic D.M} {Q' : LeviParabolic D'.M} {Q'' : LeviParabolic D''.M}
      (h₁ : a.Transports Q Q') (h₂ : b.Transports Q' Q'') (h : c.Transports Q Q'')
      {V : Type d} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ D.M V)
      (evalNegOne : X → D.M), q.z⁻¹ = evalNegOne C.x → (evalNegOne C.x) ^ 2 = 1 →
      (∀ y : X, ∀ v : V, π (evalNegOne y) v = ((C.torus (C.embed y)).toMul : ℂ) • v) →
      let B := A.factors e ε hε μ Φ
      q.LeftCocycle h₁ h₂ h π B.first B.second B.direct

end Langlands.Endoscopy.GenericIntertwining
