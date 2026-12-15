import Langlands.Endoscopy.TwistedSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Orbital quotients and the simultaneous transfer image (MW I.4.11(i)) -/

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer

universe u v w

/-- The chosen Haar measure has coordinate one. All maps below are in these coordinates. -/
structure HaarFrame where
  Line : Type u
  [add : AddCommGroup Line]
  [moduleLine : Module ℂ Line]
  coord : Line ≃ₗ[ℂ] ℂ

attribute [instance] HaarFrame.add HaarFrame.moduleLine

/-- Use twisted orbital forms on the source and stable forms on each endoscopic space. -/
structure Tests where
  Test : Type u
  [add : AddCommGroup Test]
  [moduleTest : Module ℂ Test]
  haar : HaarFrame.{u}
  Index : Type v
  orbital : Index → Test →ₗ[ℂ] ℂ

attribute [instance] Tests.add Tests.moduleTest

namespace Tests

variable (A : Tests.{u,v})

def kernel : Submodule ℂ A.Test := ⨅ i, LinearMap.ker (A.orbital i)

/-- `I` or `SI` according to the supplied orbital family. -/
abbrev Q := A.Test ⧸ A.kernel

def classOf : A.Test →ₗ[ℂ] A.Q := A.kernel.mkQ

def eval (i : A.Index) : A.Q →ₗ[ℂ] ℂ :=
  A.kernel.liftQ (A.orbital i) (iInf_le _ i)

/-- The pure tensor in the fixed trivialization of the measure line. -/
def withMeasure (f : A.Test) (μ : A.haar.Line) : A.Q := A.haar.coord μ • A.classOf f

end Tests

/-- Formal description on tests and separation on the quotient. -/
def QuotientStatement : Prop :=
  ∀ (A : Tests.{u,v}),
    (∀ f g, A.classOf f = A.classOf g ↔ ∀ i, A.orbital i f = A.orbital i g) ∧
    (∀ x y : A.Q, (∀ i, A.eval i x = A.eval i y) → x = y)

/-- One row per strongly ambient-regular stable test point. Coefficients include
all transfer and index factors for the chosen measures. -/
structure Matching (A B : Tests.{u,v}) where
  regular : Set B.Index
  coeff : regular → A.Index →₀ ℂ

namespace Matching
variable {A B : Tests.{u,v}} (m : Matching A B)

def row (j : m.regular) : A.Test →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ A.orbital (m.coeff j)

def ExistsMatches : Prop :=
  ∀ f : A.Test, ∃ g : B.Test, ∀ j : m.regular, B.orbital j.val g = m.row j f

def Determines : Prop :=
  ∀ g : B.Test, (∀ j : m.regular, B.orbital j.val g = 0) → g ∈ B.kernel

def IsTransfer (T : A.Q →ₗ[ℂ] B.Q) : Prop :=
  ∀ (f : A.Test) (j : m.regular), B.eval j.val (T (A.classOf f)) = m.row j f

end Matching

/-- Formal descent given single-datum transfer existence and stable determination. -/
def TransferDescentStatement : Prop :=
  ∀ (A B : Tests.{u,v}) (m : Matching A B), m.ExistsMatches → m.Determines →
    ∃! T, m.IsTransfer T

/-- The indices `E` and `Plus` represent elliptic data and extended pairs.
Only proper Levi occurrences need to be recorded. -/
structure Diagram where
  source : Tests.{u,v}
  Proper : Type w
  levi : Proper → Tests.{u,v}
  constant : ∀ p, source.Q →ₗ[ℂ] (levi p).Q
  E : Type w
  Plus : Type w
  [finiteE : Finite E]
  [finitePlus : Finite Plus]
  top : E ↪ Plus
  stable : Plus → Tests.{u,v}
  aut : ∀ i, Subgroup ((stable i).Q ≃ₗ[ℂ] (stable i).Q)
  Relevant : E → Type w
  pair : ∀ e, Relevant e → Plus
  restrict : ∀ e r, (stable (top e)).Q →ₗ[ℂ] (stable (pair e r)).Q
  Irrelevant : E → Type w
  auxiliary : ∀ e, Irrelevant e → Tests.{u,v}
  auxRestrict : ∀ e r, (stable (top e)).Q →ₗ[ℂ] (auxiliary e r).Q

attribute [instance] Diagram.finiteE Diagram.finitePlus

namespace Diagram
variable (D : Diagram.{u,v,w})

abbrev Extended := ∀ i, (D.stable i).Q
abbrev Elliptic := ∀ e, (D.stable (D.top e)).Q

def fixed (i : D.Plus) : Submodule ℂ (D.stable i).Q where
  carrier := {x | ∀ a ∈ D.aut i, a x = x}
  zero_mem' := fun a _ => map_zero a
  add_mem' := fun hx hy a ha => by rw [map_add, hx a ha, hy a ha]
  smul_mem' := fun c _ hx a ha => by rw [map_smul, hx a ha]

/-- MW I.4.11 (1)–(3). -/
def simultaneous : Submodule ℂ D.Extended where
  carrier := {x | (∀ i, x i ∈ D.fixed i) ∧
    (∀ e r, D.restrict e r (x (D.top e)) = x (D.pair e r)) ∧
    (∀ e r, D.auxRestrict e r (x (D.top e)) = 0)}
  zero_mem' := ⟨fun i => (D.fixed i).zero_mem, fun _ _ => map_zero _, fun _ _ => map_zero _⟩
  add_mem' := fun hx hy =>
    ⟨fun i => (D.fixed i).add_mem (hx.1 i) (hy.1 i),
     fun e r => by rw [Pi.add_apply, map_add, hx.2.1, hy.2.1, Pi.add_apply],
     fun e r => by rw [Pi.add_apply, map_add, hx.2.2, hy.2.2, add_zero]⟩
  smul_mem' := fun c _ hx =>
    ⟨fun i => (D.fixed i).smul_mem c (hx.1 i),
     fun e r => by rw [Pi.smul_apply, map_smul, hx.2.1, Pi.smul_apply],
     fun e r => by rw [Pi.smul_apply, map_smul, hx.2.2, smul_zero]⟩

def forgetLevis : D.Extended →ₗ[ℂ] D.Elliptic where
  toFun x e := x (D.top e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def projection : D.simultaneous →ₗ[ℂ] D.Elliptic := D.forgetLevis.comp D.simultaneous.subtype

def projected : Submodule ℂ D.Elliptic := LinearMap.range D.projection

def Covered : Prop :=
  ∀ i, (∃ e, D.top e = i) ∨ ∃ e r, D.pair e r = i

def cuspidal : Submodule ℂ D.source.Q := ⨅ p, LinearMap.ker (D.constant p)

def stableCuspidal (e : D.E) : Submodule ℂ (D.stable (D.top e)).Q :=
  (⨅ r, LinearMap.ker (D.restrict e r)) ⊓ (⨅ r, LinearMap.ker (D.auxRestrict e r))

def cuspidalTarget : Submodule ℂ D.Elliptic :=
  Submodule.pi Set.univ (fun e => D.stableCuspidal e ⊓ D.fixed (D.top e))

abbrev Rows := ∀ e, Matching D.source (D.stable (D.top e))

def Transfers (m : D.Rows) (T : D.source.Q →ₗ[ℂ] D.Elliptic) : Prop :=
  ∀ e, (m e).IsTransfer ((LinearMap.proj e).comp T)

/-- Analytic conclusions for the specified transfer in Haar coordinates. -/
def Image (T : D.source.Q →ₗ[ℂ] D.Elliptic) : Prop :=
  Function.Injective T ∧ LinearMap.range T = D.projected ∧ D.cuspidal.map T = D.cuspidalTarget

end Diagram

/-- Formal consequence of coverage, independent of any transfer. -/
def ProjectionInjectiveStatement : Prop :=
  ∀ (D : Diagram.{u,v,w}), D.Covered → Function.Injective D.projection

/-- MW I.4.11(i) for fixed nonarchimedean data. This is an obligation on the
realization, with no assertion that arbitrary diagrams have this property. -/
def NonarchimedeanStatement (D : Diagram.{u,v,w}) (m : D.Rows) : Prop :=
  ∃ T, D.Transfers m T ∧ (∀ S, D.Transfers m S → S = T) ∧ D.Image T

section Orbital
open MeasureTheory QuotientIntegration

/-- Unweighted full-centralizer realization, with a supplied normalization per point.
The test submodule must be integrable on every listed orbit. -/
def twistedTests {G : Type*} [Group G] {X : Type u} (B : TwistedSpace G X)
    (haar : HaarFrame.{u}) (V : Submodule ℂ (X → ℂ)) {ι : Type v} (p : ι → X)
    [∀ i, MeasurableSpace (LeftQuotient (B.centralizer (p i)))]
    (ν : ∀ i, Measure (LeftQuotient (B.centralizer (p i)))) (scale : ι → ℂ)
    (h : ∀ i (f : V), Integrable (B.orbitFunction (p i) f.val) (ν i)) : Tests.{u,v} where
  Test := V
  haar := haar
  Index := ι
  orbital i := scale i • ({
    toFun := fun f : V => B.orbitalIntegral (p i) (ν i) f.val
    map_add' := by
      intro f g
      have hadd : B.orbitFunction (p i) (f + g : V).val =
          B.orbitFunction (p i) f.val + B.orbitFunction (p i) g.val := by
        funext q
        induction q using Quotient.inductionOn with | h x => rfl
      unfold TwistedSpace.orbitalIntegral
      rw [hadd]
      exact integral_add (h i f) (h i g)
    map_smul' := by
      intro c f
      have hsmul : B.orbitFunction (p i) (c • f : V).val =
          c • B.orbitFunction (p i) f.val := by
        funext q
        induction q using Quotient.inductionOn with | h x => rfl
      unfold TwistedSpace.orbitalIntegral
      rw [hsmul]
      exact integral_smul c _ } : V →ₗ[ℂ] ℂ)

end Orbital

namespace SharedLevi

/-- Keep one orbital coordinate and kill the other test direction. -/
abbrev tests : Tests.{0,0} where
  Test := ℂ × ℂ
  haar := { Line := ℂ, coord := LinearEquiv.refl ℂ ℂ }
  Index := Unit
  orbital _ := LinearMap.fst ℂ ℂ ℂ

/-- Both elliptic coordinates restrict by the identity to `none`. -/
abbrev diagram : Diagram.{0,0,0} where
  source := tests
  Proper := Unit
  levi _ := tests
  constant _ := LinearMap.id
  E := Bool
  Plus := Option Bool
  top := ⟨some, fun _ _ h => Option.some.inj h⟩
  stable _ := tests
  aut _ := ⊥
  Relevant _ := Unit
  pair _ _ := none
  restrict _ _ := LinearMap.id
  Irrelevant _ := Empty
  auxiliary _ _ := tests
  auxRestrict _ _ := 0

def rows : diagram.Rows := fun _ =>
  { regular := Set.univ, coeff := fun _ => Finsupp.single () 1 }

def diagonal : diagram.source.Q →ₗ[ℂ] diagram.Elliptic where
  toFun x _ := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem covered : diagram.Covered := by
  intro i
  cases (show Option Bool from i) with
  | none => exact Or.inr ⟨false, (), rfl⟩
  | some e => exact Or.inl ⟨e, rfl⟩

theorem diagonal_transfers : diagram.Transfers rows diagonal := by
  intro e f j
  change tests.orbital () f =
    Finsupp.linearCombination ℂ tests.orbital (Finsupp.single () 1) f
  rw [Finsupp.linearCombination_single, one_smul]

theorem lifts (x : tests.Q) : diagonal x ∈ diagram.projected := by
  refine ⟨⟨fun _ => x, ?_⟩, rfl⟩
  refine ⟨?_, fun _ _ => rfl, fun _ r => Empty.elim r⟩
  intro i a ha
  change a = 1 at ha
  subst a
  rfl

/-- Both entries separately occur, but the pair of classes with values zero and one does not. -/
theorem obstruction :
    (fun b : Bool => tests.classOf (if b then 1 else 0, 0)) ∉ diagram.projected := by
  rintro ⟨x, hx⟩
  have h : x.val (some false) = x.val (some true) :=
    (x.property.2.1 false ()).trans (x.property.2.1 true ()).symm
  have he : diagram.projection x false = diagram.projection x true := h
  rw [hx] at he
  exact zero_ne_one (congrArg (tests.eval ()) he)

end SharedLevi

end Langlands.Endoscopy.SimultaneousTransfer
