import Langlands.Stabilization.Descent.DescentUniform
import Langlands.Stabilization.Descent.DescentRepresentatives
import Langlands.Stabilization.Descent.CentralizerDescent

/-! # The sum over rational descent classes in MW VII.8.1 -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Global Endoscopy.SimultaneousTransfer Filter
open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit Endoscopy.LocalDuality
open scoped Classical RestrictedProduct CategoryTheory.MonObj

universe u v

namespace DescentAssembly

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

/-- A quasi-split inner occurrence for the group attached to an endoscopic
index. The parameter of the identity gives the unipotent coefficient. -/
structure Occurrence (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) where
  system : GeometricCoefficients.System.{v} F V
  params : system.Parameters
  index : system.Inner
  identity : (system.input index.val).Point
  one : identity.val = 1
  τ : ℝ
  weyl : Type
  [finite : Finite weyl]

namespace Occurrence

variable (o : Occurrence F V)

abbrev group := o.system.input o.index.val

def unipotent : o.group.stable.Q →ₗ[ℂ] ℂ :=
  o.group.lift.val.dualMap
    (o.params.SA o.index ((o.params.data o.index.val).chi ⟨_, Set.mem_range_self o.identity⟩))

def factor : ℂ := (↑o.τ : ℂ)⁻¹ * Nat.card o.weyl

end Occurrence

/-- One rational representative in the fibre over a tuple at `V`. -/
abbrev Lift (P : DescentPlaces F) (V : Finset (Place F)) (R : Finset P.D.Y)
    (x : P.Profile V) := {d : R // P.profile V d.val = x}

/-- The common auxiliary groups and character are independent of the
endoscopic index. Only the rows at relevant local classes are needed. -/
structure Family (P : DescentPlaces F) (V : Finset (Place F)) (R : Finset P.D.Y) where
  H : Type
  [finH : Fintype H]
  A : H → ∀ v, Set (P.Local v)
  o : H → Occurrence.{v} F V
  C : ℝ
  c : P.Profile V → ℝ
  m : R → DescentUniform.Volume.{u}
  U : Finset (Place F) → R → Type
  [grp : ∀ W d, Group (U W d)]
  [fin : ∀ W d, Fintype (U W d)]
  row : ∀ h, ∀ x : {x // P.RelevantAt V (A h) x},
    DescentUniform.Row (o h).group.stable (Lift P V R x.val) (fun W d => U W d.val)
  G : Place F → Type
  [grpG : ∀ v, Group (G v)]
  K : ∀ v, Subgroup (G v)
  ω : (Πʳ v, [G v, K v]) →* ℂˣ
  s : ∀ W d, U W d → Πʳ v, [G v, K v]
  b : Finset (Place F) → R → Πʳ v, [G v, K v]

namespace Family

attribute [instance] finH grp fin grpG

variable {P : DescentPlaces F} {R : Finset P.D.Y} (Y : Family P V R)

abbrev Profiles (h : Y.H) := {x // P.RelevantAt V (Y.A h) x}

abbrev Indices (d : R) := {h // P.Relevant (Y.A h) d.val}

def weight (W : Finset (Place F)) (d : R) (a : Y.U W d) : ℂˣ := Y.ω (Y.s W d a * Y.b W d)

/-- The hypotheses at each relevant pair, with no lift chosen in advance. -/
def Comparisons : Prop :=
  ∀ h, ∀ x : Y.Profiles h,
    (Y.row h x).First ∧ (Y.row h x).Ratio Y.C (fun d => Y.m d.val) ∧
    (∀ d : Lift P V R x.val, Y.c x.val = ((Y.m d.val).GV.index : ℝ)⁻¹) ∧
    ∀ᶠ W in atTop, ∀ d a, (Y.row h x).weight W d a = Y.weight W d.val a

/-- The right hand side of VII.5.9(2) with the two common cardinal factors removed. -/
def localSum [Fintype (P.Profile V)] (h : Y.H) : ℂ :=
  Y.C * (Y.o h).factor * ∑ x : Y.Profiles h,
    (Y.c x.val : ℂ) * (Y.o h).unipotent (Y.row h x).transfer

/-- The transferred test indexed by a rational representative and a
relevant endoscopic index. -/
def test (W : Finset (Place F)) (d : R) (a : Y.U W d) (h : Y.Indices d) :
    (Y.o h.val).group.stable.Q :=
  (Y.row h.val ⟨P.profile V d.val, fun v => h.property v.val⟩).test W ⟨d, rfl⟩ a

/-- The inner sum of VII.8.1(1). -/
def X (W : Finset (Place F)) (d : R) (a : Y.U W d) : ℂ :=
  ∑ h : Y.Indices d, (Y.o h.val).factor * (Y.o h.val).unipotent (Y.test W d a h)

def rationalSum (W : Finset (Place F)) : ℂ :=
  ∑ d : R, (↑(Y.m d).mass : ℂ) * ((Nat.card (Y.U W d) : ℂ)⁻¹ *
    ∑ a, (Y.weight W d a : ℂ) * Y.X W d a)

end Family
end DescentAssembly

open DescentAssembly

/-- Passage from the sum of the expressions VII.5.9(2) to VII.8.1(1),
with the same two cardinal factors suppressed on both sides. -/
def DescentAssemblyStatement : Prop :=
  DescentRepresentativesStatement → DescentUniformStatement.{u,0,0} →
  ∀ {F : Type} [Field F] [NumberField F] (P : DescentPlaces F) (V : Finset (Place F))
    [Fintype (P.Profile V)] (X : Type) [MulAction P.G X] (point : X),
    P.D.j.range ≤ MulAction.stabilizer P.G point →
    (P.D.j.range.subgroupOf (MulAction.stabilizer P.G point)).FiniteIndex →
    (∃ X₀ : Finset P.D.Y, ∀ y ∈ P.outside V, ∃ z ∈ X₀, ∃ g ∈ fixedGroup P.Γ P.G,
      y.val⁻¹ • point = g • (z.val⁻¹ • point)) →
    (∃ R, P.Represents V R) ∧
    ∀ R, P.Represents V R → ∀ Y : Family.{u,v} P V R,
      (∀ h, P.GoodAway V (Y.A h)) → Y.Comparisons →
      ∀ᶠ W in atTop, V ⊆ W ∧ (∑ h, Y.localSum h) = Y.rationalSum W

end Langlands.Stabilization.Descent
