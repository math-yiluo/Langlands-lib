import Langlands.Endoscopy.GenericIntertwining.ClassicalPinned
import Langlands.Endoscopy.GenericIntertwining.PadicLeftCocycle
import Langlands.Endoscopy.Classical.TitsProduct
import Langlands.LocalFactor.CommonClosureCoherence

/-! # The p-adic left cocycle on classical paths and Tits lifts -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureSpectral
open LocalFactor.CommonClosureWeilDeligne LocalFactor.NonabelianSystem VirtualRepresentation
open ClassicalTits LiftScalar ClassicalWeight ClassicalFold ClassicalPinned PadicLift Aubert.General
open scoped Classical

universe u v l g d

namespace PadicClassical

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)
  (ψ : AdditiveCharacter F E)

/-- A splitting field for the diagram with the character of its quotient. -/
inductive Splitting where
  | split
  | quadratic (B : FieldData F E ψ)
      (index : ((weilSubgroup F B.L).subgroupOf (weilSubgroup F E)).index = 2)
      (η : weilSubgroup F E →ₜ* ℂˣ) (hne : η ≠ 1) (hsq : η ^ 2 = 1)
      (kernel : ∀ w, η w = 1 ↔ w.val ∈ weilSubgroup F B.L)

variable {F E ψ}

def Splitting.sign : Splitting F E ψ → weilSubgroup F E →ₜ* ℂˣ
  | .split => 1
  | .quadratic _ _ η _ _ _ => η

/-- Use the base field itself for the split rank-one constant. -/
def base (μ : SelfDualMeasure F E ψ) : FieldData F E ψ :=
  ⟨E, le_rfl, by rw [traceCharacter_self]; exact μ⟩

/-- The three rank-one models. Only the first is used for a split diagram. -/
def Splitting.root (μ : SelfDualMeasure F E ψ) : Splitting F E ψ → Shape → RootData F E ψ
  | .split, _ => .sl (base μ)
  | .quadratic _ _ _ _ _ _, .split => .sl (base μ)
  | .quadratic B _ _ _ _ _, .pair => .sl B
  | .quadratic B _ η hn hs hk, .unitary => .su (base μ) B B.le η hn hs hk

variable {k : Kind} {n : ℕ}

/-- Local data on the dual weight spaces and the diagram, with conditions
only on the individual actions. -/
structure Parameter (ψ : AdditiveCharacter F E) (w : weilSubgroup F E)
    (L : Levi k n) (P : Path (Weight n)) where
  splitting : Splitting F E ψ
  split : splitting = .split → ∀ α, L.galois.act α = α
  pair : Weight n → Pair.{u,v} F E
  cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous
  opposite : ∀ β ∈ P.returning,
    Nonempty (WeilDeligneRepresentation.Equiv (pair β).dual (pair (-β)))
  torus : Lattice n →+ Additive ℂˣ
  pinned : Weight n → FiniteRepresentation.{0,u,max u v} ℂ (weilSubgroup F E)
  continuous : ∀ β, (pinned β).IsContinuous
  basis : ∀ β ∈ P.returning, RootBasis L splitting.sign β (pinned β)
  levi : ∀ β ∈ P.returning, PadicLift.LeviPart w (pair β) (pinned β) torus (lines L β)

variable {w : weilSubgroup F E} {L : Levi k n} {P : Path (Weight n)}

/-- Evaluate epsilon on the actual Weil–Deligne pairs and lambda on the
rank-one fields determined by the diagram and the orbit-sum label. -/
def Parameter.factors (D : Parameter.{u,v} ψ w L P) (R : Path (Lattice n))
    (e : ReciprocityFamily F) (ε : Assignment.{u,v} F) (hε : IsSystem F e ε)
    (μ : SelfDualMeasure F E ψ) (Φ : GeometricFrobenius F E) :
    Factors (Weight n) (Lattice n) (Virtual.{u,v} F E) where
  dual := P
  reduced := R
  epsilon β := conditionalEpsilonValue F e ε hε E ψ μ.val (D.pair β) (D.cont β) Φ (1/2)
  rank z := (D.splitting.root μ (shape L z)).toRank e ε hε μ

end PadicClassical

/-- Left translation for the Tits correction, conditional on the action of
the parameter, its duality and the central character comparison. -/
def PadicClassicalStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (e : ReciprocityFamily F)
    (ε : Assignment.{u,v} F) (hε : IsSystem F e ε) (E : Extension F)
    (ψ : AdditiveCharacter F E) (μ : SelfDualMeasure F E ψ)
    (w : weilSubgroup F E), reciprocityUnits F e E w = -1 →
  ∀ (Φ : GeometricFrobenius F E) {k : Kind} {n : ℕ} (L M N : Levi k n), Form L →
  ∀ (a b : Signed n) (P : Path (Weight n)) (x : L.splitCenter) (c : Weight n → L.splitCenter)
    (A R : Path (Lattice n)),
    ClassicalWeight.Realizes L M N a b P x c → ClassicalFold.Realizes L M N a b A R →
  ∀ (J : PadicClassical.Parameter.{u,v} ψ w L P)
    {K : Type l} [Field K] [Algebra E.field K]
    {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {U : Frame k n K G} {D D' D'' : Parabolic G} (h : U.Realizes L D E.field)
    {r : Lift D D'} {s : Lift D' D''} {t : Lift D D''} (q : Correction h a b r s t)
    {Q : LeviParabolic D.M} {Q' : LeviParabolic D'.M} {Q'' : LeviParabolic D''.M}
    (h₁ : r.Transports Q Q') (h₂ : s.Transports Q' Q'') (h₃ : t.Transports Q Q'')
    {V : Type d} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ D.M V),
    (∀ y : L.splitCenter, ∀ v : V,
      π (Frame.eval h y (-1)) v = ((J.torus y.val).toMul : ℂ) • v) →
    let B := J.factors R e ε hε μ Φ
    q.p.LeftCocycle h₁ h₂ h₃ π B.first B.second B.direct

end Langlands.Endoscopy.GenericIntertwining
