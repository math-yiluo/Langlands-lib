import Langlands.Endoscopy.CoTempered.ComponentAssignment
import Langlands.Representation.Aubert.Twisted.TerminalFunctor
import Langlands.Representation.Smooth.IrreducibleClassDetection

/-! # A moved constituent for an index-two group -/

noncomputable section
set_option maxHeartbeats 1200000
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Langlands.Aubert.Twisted HarmonicAnalysis
open SmoothRep SmoothRep.FiniteLengthGrothendieckGroup

universe i g r

namespace InitialComponent
variable {L : LocalGroup.{g}} {D : IndexTwo L.identity.toSubgroup}
  [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup]
  {ι : Type i} [Fintype ι] [LinearOrder ι] (C : IndexTwo.TerminalData D ι)
  (π : L.Irr.{g,max i g r})

local notation "res" => SmoothRep.restrictSubgroup L.identity.toSubgroup

/-- Degree `k` with the signed action of the full group. -/
def term (k : ℕ) : SmoothRep.{0,g,max i g r} ℂ L.X :=
  SmoothRep.of (degreeExtension.{i,g,max i r} D C.dec C.closed C.unimod C.anti C.mono C.action
    C.conj C.square (res (L.model π)) ((L.model π).representation D.ε) (C.component.{i,g,max i r} (L.model π))
    (D.epsilon_epsilon (L.model π).representation) k)
    (degreeExtension_isSmooth.{i,g,max i r} D C.dec C.closed C.unimod C.anti C.mono C.action
      C.conj C.square (res (L.model π)) ((L.model π).representation D.ε) (C.component.{i,g,max i r} (L.model π))
      (D.epsilon_epsilon (L.model π).representation) C.isOpen k)

/-- The first differential with this action. -/
def first : (term C π 0).representation.IntertwiningMap (term C π 1).representation :=
  differentialExtension.{i,g,max i r} D C.dec C.closed C.unimod C.anti C.mono C.action C.conj C.square
    (res (L.model π)) ((L.model π).representation D.ε) (C.component.{i,g,max i r} (L.model π))
    (D.epsilon_epsilon (L.model π).representation) 0

/-- The two term classes, exactness at zero, and realization of the assigned
model by the degree-one terminal quotient. -/
structure OneStep (M : L.AubertModels.{g,max i g r}) (τ : L.Irr.{g,max i g r}) : Prop where
  len₀ : (term C π 0).HasFiniteLength
  len₁ : (term C π 1).HasFiniteLength
  zero : ofRepresentation (term C π 0) len₀ = ofRepresentation (L.model π)
    (hasFiniteLength_of_isIrreducible π.val.exists_eq.choose_spec.choose)
  one : ofRepresentation (term C π 1) len₁ = ofRepresentation (L.model π)
    (hasFiniteLength_of_isIrreducible π.val.exists_eq.choose_spec.choose) +
    ofRepresentation (L.model τ) (hasFiniteLength_of_isIrreducible τ.val.exists_eq.choose_spec.choose)
  injective : Function.Injective (first C π)
  terminal : Nonempty ((C.fullObj.{i,g,max i r} 1 (L.model π)).representation.Equiv (M.sharp π).representation)

/-- A distinct extension on the split plane and the uncorrected outer trace. -/
structure Plane (L : LocalGroup.{g}) (M : L.AubertModels.{g,r}) (π τ : L.Irr.{g,r}) : Prop where
  distinct : π ≠ τ
  overlap : ∃ P : Representation.IntertwiningMap
    ((L.model τ).representation.comp L.identity.toSubgroup.subtype)
    ((L.model π).representation.comp L.identity.toSubgroup.subtype), P ≠ 0
  computes : M.Computes π
  rank : M.rank π = 1
  raw : ∀ f : SchwartzBruhat L.X, (∀ x, x ∈ L.identity → f x = 0) → M.outer π f = L.theta π f

end InitialComponent

/-- The degree-one quotient gives the other constituent. In degree zero with
assigned rank one, a distinct extension rules out a fixed point. -/
def InitialComponentExchangeStatement : Prop :=
  (∀ {L : LocalGroup.{g}} {D : IndexTwo L.identity.toSubgroup}
    [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup]
    {ι : Type i} [Fintype ι] [LinearOrder ι] (C : IndexTwo.TerminalData D ι)
    (M : L.AubertModels.{g,max i g r}) (π τ : L.Irr.{g,max i g r}),
    InitialComponent.OneStep C π M τ → M.dual π = τ) ∧
  (∀ {L : LocalGroup.{g}} (_ : IndexTwo L.identity.toSubgroup)
    (M : L.AubertModels.{g,r}) (π τ : L.Irr.{g,r}),
    InitialComponent.Plane L M π τ → M.dual π ≠ π)

end Langlands.Endoscopy.CoTempered
