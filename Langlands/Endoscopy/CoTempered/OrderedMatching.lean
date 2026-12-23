import Langlands.Endoscopy.CoTempered.OrderedRational

/-! # Matching on the full twisted Levi from product quotient charts -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification HarmonicAnalysis SimultaneousTransfer
open Tempered MeasureTheory TraceFormula QuotientIntegration
open scoped Classical SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe u g d

namespace OrderedMatching

/-- The measure and the weighted integrand of one rational class. -/
structure Form (P : Type u) where
  Q : Type u
  [space : MeasurableSpace Q]
  ν : Measure Q
  eval : P → Q → ℂ

attribute [instance] Form.space

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X X' : SourceSpace F} {V V' : StableSpace F}
    (m : LocalMatching X V) (n : LocalMatching X' V')

section
open scoped CategoryTheory.MonObj

/-- Full stabilizer quotient, with the raw transfer factor. -/
def source (δ : m.N.rows V.E) (p : ↥(m.reps δ).reps) : Form X.tests.Test where
  Q := LeftQuotient ((rationalTwist X.α).centralizer p.val.val)
  ν := (X.D.full p.val).ν
  eval f q := Transfer.rawFactor m.A δ.val p.val *
    weightedOrbit (rationalTwist X.α) p.val.val le_rfl X.D.ω
      (show SchwartzBruhat (GroupScheme.rationalPoints X.G) from f) q

/-- One auxiliary lift with the prescribed central character. -/
def target (δ : m.N.rows V.E) (p : ↥(V.S.representatives δ.val).reps) : Form V.tests.Test where
  Q := LeftQuotient (neutralPoints (V.S.projection p.val).i)
  ν := (V.S.measures p.val).ν
  eval f := V.E.restriction V.S.χ V.S.action p.val (V.S.projection p.val) f

end

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : ι → LocalGroup.{g}}
    [∀ i, SecondCountableTopology (A i).X] [∀ i, SecondCountableTopology (B i).X]
    {Γ : ι → Type g} {η : ∀ i, (A i).X →* (A i).X}
    (O : LeviOrbitFamily.{0,g,d,g} Γ (fun i => (A i).haar) η)
    (E : LeviOrbitFamily.{0,g,d,g} Γ (fun i => (B i).haar) (fun i => MonoidHom.id (B i).X))

/-- Reindex the rational classes of the full row and split each of its
quotients. The comparison is pointwise before integration. -/
def Splits (γ : ∀ i, Γ i) {P P' I J : Type u} (D : I → Form P) (D' : J → Form P')
    (u : (∀ i, (A i).X) → P) (f : P') (c : ℂ) : Prop :=
  ∃ e : (∀ i, O.R i (γ i)) × I ≃ J, ∀ r j,
    let x := fun i => O.point i (γ i) (r i)
    let μ := (O.atTuple γ r).quotient
    let L := D' (e (r,j))
    SFinite μ ∧ SFinite (D j).ν ∧
      ∃ t : LeftQuotient (twistedCentralizer (piTwist η) x) × (D j).Q ≃ᵐ L.Q,
        MeasurePreserving t (μ.prod (D j).ν) L.ν ∧
        ∀ q y, L.eval f (t (q,y)) = c * (∏ i, O.weight i (γ i) (r i)) *
          (D j).eval (u (twistedOrbitFunction (piTwist η) x id q)) y

/-- Every strongly regular full row is covered by cycle and residual
coordinates. The two changes of variables have a common scalar. -/
def Charts (u : (∀ i, (A i).X) → X.tests.Test) (v : (∀ i, (B i).X) → V.tests.Test)
    (f : X'.tests.Test) (h : V'.tests.Test) (a : ℂ) : Prop :=
  ∀ ε : n.N.rows V'.E, ∃ (γ : ∀ i, Γ i) (δ : m.N.rows V.E) (c : ℂˣ),
    Splits O γ (source m δ) (source n ε) u f ((c : ℂ) * a) ∧
    Splits E γ (target m δ) (target n ε) v h (c : ℂ)

end OrderedMatching

open OrderedMatching

set_option maxHeartbeats 1800000 in
/-- The iterated equalities imply genuine matching for the full rational
datum, including arbitrary choices of rational representatives. -/
def OrderedMatchingStatement : Prop :=
  Transfer.OrbitalStatement.{u} → Transfer.MatchingStatement.{u} →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X X' : SourceSpace F} {V V' : StableSpace F}
    (m : LocalMatching X V) (n : LocalMatching X' V')
    {ι : Type} [Fintype ι] [DecidableEq ι] {A B : ι → LocalGroup.{g}}
    [∀ i, SecondCountableTopology (A i).X] [∀ i, SecondCountableTopology (B i).X]
    {Γ : ι → Type g} {η : ∀ i, (A i).X →* (A i).X}
    (O : LeviOrbitFamily.{0,g,d,g} Γ (fun i => (A i).haar) η)
    (E : LeviOrbitFamily.{0,g,d,g} Γ (fun i => (B i).haar) (fun i => MonoidHom.id (B i).X))
    (u : (∀ i, (A i).X) → X.tests.Test) (v : (∀ i, (B i).X) → V.tests.Test)
    (f : X'.tests.Test) (h : V'.tests.Test) (a : ℂ),
    Charts m n O E u v f h a →
    (∀ δ : m.N.rows V.E, ∃ (p : SchwartzBruhat (∀ i, (A i).X))
      (q : SchwartzBruhat (∀ i, (B i).X)),
      (∀ z, p z = Transfer.transferSum X.D (Transfer.rawFactor m.A) δ.val (m.reps δ) (u z)) ∧
      (∀ z, q z = Transfer.stableOrbitalIntegral V.S δ.val (V.S.representatives δ.val) (v z)) ∧
      ∀ γ, a * O.productSum γ p = E.productSum γ q) →
    Transfer.Matches n.A f h

end Langlands.Endoscopy.CoTempered
