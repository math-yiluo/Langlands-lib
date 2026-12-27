import Langlands.Stabilization.Descent.DescentSelection
import Langlands.Global.AdelicGroupLocalPoints
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Rational representatives before and after imposing relevance -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Global Endoscopy.TwistedConjugacy Endoscopy.StableOrbit Endoscopy.LocalDuality

/-- Geometric inclusions of the descent subgroup and their localizations.
`K` specifies the unramified representatives outside the distinguished places. -/
structure DescentPlaces (F : Type) [Field F] [NumberField F] where
  Γ : Type
  I : Type
  G : Type
  [grpΓ : Group Γ]
  [topΓ : TopologicalSpace Γ]
  [grpI : Group I]
  [grpG : Group G]
  [actI : MulDistribMulAction Γ I]
  [actG : MulDistribMulAction Γ G]
  D : DescentInclusion Γ I G
  Δ : Place F → Type
  J : Place F → Type
  H : Place F → Type
  [grpΔ : ∀ v, Group (Δ v)]
  [topΔ : ∀ v, TopologicalSpace (Δ v)]
  [grpJ : ∀ v, Group (J v)]
  [grpH : ∀ v, Group (H v)]
  [actJ : ∀ v, MulDistribMulAction (Δ v) (J v)]
  [actH : ∀ v, MulDistribMulAction (Δ v) (H v)]
  E : ∀ v, DescentInclusion (Δ v) (J v) (H v)
  r : ∀ v, D.Localization (E v)
  K : ∀ v, Set (E v).Y

namespace DescentPlaces

attribute [instance] grpΓ topΓ grpI grpG actI actG grpΔ topΔ grpJ grpH actJ actH

variable {F : Type} [Field F] [NumberField F] (P : DescentPlaces F)

abbrev Local (v : Place F) := ↥(Set.range (P.E v).doubleClass)

def atPlace (v : Place F) (y : P.D.Y) : P.Local v :=
  ⟨(P.E v).doubleClass ((P.r v).localize y), _, rfl⟩

abbrev Profile (V : Finset (Place F)) := ∀ v : V, P.Local v.val

def profile (V : Finset (Place F)) (y : P.D.Y) : P.Profile V := fun v => P.atPlace v.val y

def outside (V : Finset (Place F)) : Set P.D.Y :=
  {y | ∀ v ∉ V, (P.r v).meets (P.K v) y}

def fibre (V : Finset (Place F)) (x : P.Profile V) : Set P.D.Y :=
  {y | y ∈ P.outside V ∧ P.profile V y = x}

/-- Local relevance at unramified representatives, as in VII.5.5(4). -/
def GoodAway (V : Finset (Place F)) (A : ∀ v, Set (P.Local v)) : Prop :=
  ∀ v ∉ V, ∀ k ∈ P.K v, (⟨(P.E v).doubleClass k, k, rfl⟩ : P.Local v) ∈ A v

def Relevant (A : ∀ v, Set (P.Local v)) (y : P.D.Y) : Prop := ∀ v, P.atPlace v y ∈ A v

def RelevantAt (V : Finset (Place F)) (A : ∀ v, Set (P.Local v)) (x : P.Profile V) : Prop :=
  ∀ v : V, x v ∈ A v.val

/-- One choice of representatives of the rational double classes. -/
def Represents (V : Finset (Place F)) (R : Finset P.D.Y) : Prop :=
  (↑R : Set P.D.Y) ⊆ P.outside V ∧
    Set.BijOn P.D.doubleClass (↑R) (P.D.doubleClass '' P.outside V)

end DescentPlaces

/-- VII.7.1(1) and the union over local classes in VII.8.1, from the
finite conjugacy input and the finite component index. -/
def DescentRepresentativesStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (P : DescentPlaces F) (V : Finset (Place F))
    (X : Type) [MulAction P.G X] (η : X),
    P.D.j.range ≤ MulAction.stabilizer P.G η →
    (P.D.j.range.subgroupOf (MulAction.stabilizer P.G η)).FiniteIndex →
    (∃ X₀ : Finset P.D.Y, ∀ y ∈ P.outside V, ∃ z ∈ X₀, ∃ g ∈ fixedGroup P.Γ P.G,
      y.val⁻¹ • η = g • (z.val⁻¹ • η)) →
    (∀ y z, P.D.doubleClass y = P.D.doubleClass z →
      P.profile V y = P.profile V z ∧
      ∃ g ∈ fixedGroup P.Γ P.G, y.val⁻¹ • η = g • (z.val⁻¹ • η)) ∧
    (P.D.doubleClass '' P.outside V).Finite ∧
    (∃ R, P.Represents V R) ∧
    ∀ R, P.Represents V R →
      (∀ x : P.Profile V,
        Set.BijOn P.D.doubleClass {y | y ∈ R ∧ P.profile V y = x}
          (P.D.doubleClass '' P.fibre V x)) ∧
      ∀ A, P.GoodAway V A →
        (∀ y ∈ P.outside V, P.Relevant A y ↔ P.RelevantAt V A (P.profile V y)) ∧
        Set.BijOn P.D.doubleClass {y | y ∈ R ∧ P.RelevantAt V A (P.profile V y)}
          (P.D.doubleClass '' {y | y ∈ P.outside V ∧ P.Relevant A y})

end Langlands.Stabilization.Descent
