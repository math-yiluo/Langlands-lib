import Langlands.Endoscopy.Classification.LateComponentOccurrence
import Langlands.Endoscopy.Classification.LateComponentTrace
import Langlands.Endoscopy.Classification.AutomorphicTerm
import Langlands.Stabilization.Global.HeckeMultiplicityCopy

/-! # The two local character formulas for a pointed automorphic copy -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
open Langlands.TraceFormula.IsotypicTrace Langlands.HarmonicAnalysis
open Langlands.Analysis.OperatorIdeals
namespace Langlands.Endoscopy.Classification
universe g r

namespace LocalGroup
variable {L : LocalGroup.{g}}

theorem ComponentChoice.finiteIndex (S : L.ComponentChoice) :
    L.identity.toSubgroup.FiniteIndex := by
  constructor
  cases S with
  | connected h => simp [h]
  | reflected h _ => simp [h]

variable (L) {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (D : HeckeDiscrete X) (a : D.Parts) (v : FinitePlace F)
    (e : L.identity.toSubgroup ≃ₜ* PlaceGroupPoints F X.G (.inr v))

/-- The action of the local identity subgroup on the chosen automorphic copy. -/
abbrev placeCopy :=
  (D.copyAction a).comp ((ofPlace F X.G (.inr v)).comp e.toMonoidHom)

/-- The connected factor inside the pointed copy and a full label above it. -/
structure CopyFactor where
  connected : L.onIdentity.Irr.{g,r}
  inclusion : (L.onIdentity.model connected).representation.IntertwiningMap
    (toRepresentation (L.placeCopy D a v e))
  inj : Function.Injective inclusion
  form : InvariantPositiveForm (toRepresentation (L.placeCopy D a v e))
  hilbert : ∀ x y, form.inner x y = inner ℂ x y
  occurrence : L.ComponentOccurrence (L.onIdentity.model connected).representation
    (toRepresentation (L.placeCopy D a v e)) inclusion

variable {L D a v e}

def CopyFactor.discrete (T : L.CopyFactor.{g,r} D a v e) (S : L.ComponentChoice) :
    L.DiscreteTerm.{g,r,g} :=
  let := S.finiteIndex
  T.occurrence.toDiscreteTerm T.form

def CopyFactor.FactorsTrace (T : L.CopyFactor.{g,r} D a v e) (S : L.ComponentChoice) : Prop :=
  (∃ c : ℝ, (c = 1 ∨ c = 1 / 2) ∧ ∀ f,
    L.onIdentity.theta T.connected (L.inside (S.average f)) =
      (c : ℂ) * L.theta (T.discrete S).label f.val) ∧
  ∃ C : ((D.copyOf a).space →L[ℂ] (D.copyOf a).space) → ℂ,
    ∀ (f : L.IdentityTest) (A Y : (D.copyOf a).space →L[ℂ] (D.copyOf a).space),
      (∀ x, A x = ∫ y, L.inside f y • L.placeCopy D a v e y x ∂L.onIdentity.haar) →
      (∀ y x, Y (L.placeCopy D a v e y x) = L.placeCopy D a v e y (Y x)) →
      IsTraceClass (A ∘L Y) →
      operatorTrace (A ∘L Y) = L.onIdentity.theta T.connected (L.inside f) * C Y

end LocalGroup

/-- One pair of connected and full labels works for all local tests on the copy. -/
def LateCopyFactorStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    [∀ w : FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F X.G (.inr w))]
    (D : HeckeDiscrete X) (a : D.Parts) (L : LocalGroup.{g})
    [SecondCountableTopology L.X] [L.haar.Regular] (S : L.ComponentChoice)
    (v : FinitePlace F) (e : L.identity.toSubgroup ≃ₜ* PlaceGroupPoints F X.G (.inr v)),
    ∃ T : L.CopyFactor.{g,r} D a v e, T.FactorsTrace S

end Langlands.Endoscopy.Classification
