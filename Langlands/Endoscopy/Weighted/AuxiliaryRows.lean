import Langlands.Endoscopy.Weighted.AuxiliaryGerms

/-! # Translating one auxiliary matching on the geometric dual -/

noncomputable section
open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v t s
variable {B : Tests.{u,v}} {C : Type s} [TopologicalSpace C]

/-- A single matching into the stable quotient. The lift and the central
translations need their test descriptions only on the geometric duals. -/
structure AuxiliaryRows (D : Auxiliary B) (q : B.Index → C) (V : Set B.Index) where
  height : AuxiliaryHeight D q
  Y : Type s
  [top : TopologicalSpace Y]
  [t2 : T2Space Y]
  [lc : LocallyCompactSpace Y]
  [td : TotallyDisconnectedSpace Y]
  p : D.aux.Index → Y
  O : OrbitalSpace D.aux p
  d : C → Y
  continuous : Continuous d
  m : Matching D.aux B
  sub : V ⊆ m.regular
  matched : MatchedInvariants m p q d
  T : D.aux.Q →ₗ[ℂ] B.Q
  transfer : m.IsTransfer T
  lift : ∀ δ ∈ geometric B (classFilter q), D.lift δ = T.dualMap δ
  z : D.C → OrbitalTranslation D.aux
  translate : ∀ x, ∀ γ ∈ geometric D.aux (classFilter p), D.translate x γ = (z x).onDist γ
  action : D.C → Y → Y
  cont : ∀ x, Continuous (action x)
  classes : ∀ x i, p ((z x).index i) = action x (p i)

attribute [instance] AuxiliaryRows.top AuxiliaryRows.t2 AuxiliaryRows.lc AuxiliaryRows.td

/-- Support, test representatives and regular lifting for all central translates. -/
def AuxiliaryTransportStatement : Prop :=
  ∀ (B : Tests.{u,v}) (C : Type s) [TopologicalSpace C] [TopologicalSpace B.Index]
    (D : Auxiliary B) (q : B.Index → C) (V : Set B.Index) (R : AuxiliaryRows D q V),
    Continuous q → Dense V → (∀ f : B.Q, Continuous fun j => B.eval j f) →
    (∀ c, (geometricAt B (classFilter q c)).map D.lift ≤
      geometricAt D.aux (classFilter R.p (R.d c))) ∧
    ∀ x, (∀ δ ∈ geometric B (classFilter q),
      D.atCenter x δ = (R.z x).onDist (R.T.dualMap δ)) ∧
      (geometric B (classFilter q)).map (D.atCenter x) ≤ geometric D.aux (classFilter R.p) ∧
      ∀ c, D.LocalLift q V c x R.p (R.action x ∘ R.d)

variable {D : Auxiliary B} {q : B.Index → C} {V : Set B.Index}
  {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {J : Type} [Fintype J]

/-- Lifted central shifts commute on raw tests with the auxiliary center.
The matching law is imposed only on regular rows, locally at the identity. -/
structure AuxiliaryMotion (R : AuxiliaryRows D q V) (S : Finset (J → ℤ))
    (b : Torus F J → OrbitalTranslation B) where
  a : Torus F J → OrbitalTranslation D.aux
  rows : ∀ᶠ t in 𝓝 1, TranslatedRows R.m (a t) (b t) 1
  commute : ∀ x, ∀ᶠ t in 𝓝 1, Function.Commute (R.z x).test (a t).test
  W : WeightedDescent D.aux S
  ordinary : W.Realizes D.ordinary (fun t => (a t).onDist) coordinateRadius
  covers : ∀ γ, R.O.OnFiniteOrbits γ → γ ∈ W.space

/-- The same auxiliary ordinary descent diagram works for all the central
cosets needed for a given stable geometric distribution. -/
def AuxiliaryShiftStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (J : Type) [Fintype J] (S : Finset (J → ℤ))
    (B : Tests.{u,v}) (C : Type s) [TopologicalSpace C] [LocallyCompactSpace C]
    [TopologicalSpace B.Index] (D : Auxiliary B) (q : B.Index → C) (V : Set B.Index)
    (R : AuxiliaryRows D q V) (b : Torus F J → OrbitalTranslation B)
    (σ : Torus F J → C → C) (A : AuxiliaryMotion R S b),
    Continuous q → Dense V → (∀ f : B.Q, Continuous fun j => B.eval j f) →
    (∀ t, Continuous (σ t)) → (∀ t j, q ((b t).index j) = σ t (q j)) →
    (∀ c, Tendsto (fun t => σ t c) (𝓝 1) (𝓝 c)) →
    ∀ δ ∈ geometric B (classFilter q),
      (∀ x, D.atCenter x δ ∈ A.W.space ∧
        ∀ᶠ t in 𝓝 1, D.atCenter x ((b t).onDist δ) = (A.a t).onDist (D.atCenter x δ)) ∧
      D.ShiftData S coordinateRadius (fun t => (b t).onDist) δ

def AuxiliaryRowsStatement : Prop :=
  AuxiliaryTransportStatement.{u,v,s} ∧ AuxiliaryShiftStatement.{u,v,t,s}

end Langlands.Endoscopy.Weighted.Unramified
