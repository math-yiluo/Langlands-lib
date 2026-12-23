import Langlands.Stabilization.Global.SupplementaryTraces
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupTrace

/-! # Finite Fourier inversion on a block of standard characters -/

noncomputable section
set_option autoImplicit false
open scoped Classical ComplexOrder
open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.Ordinary.WeightedCharacter

namespace Langlands.Stabilization.Global
universe y z

variable {H : Type} [Group H] [TopologicalSpace H] {M : HaarData H}
  {Q : Submodule ℂ (H → ℂ)}

namespace LiftedTrace
variable (T : LiftedTrace.{y} M Q)

abbrev Label := RGroup.Label T.Z T.χ

def lifts : Finset T.extension := Finset.univ.filter (RGroup.Essential T.Z T.χ)

/-- The lifted character for any element of the cover. -/
def atLift (r : T.extension) (f : Q) : ℂ := operatorTrace (T.R r ∘L T.induction.act f)

end LiftedTrace

/-- The integrated induced representation and the resolution by standard
modules indexed by the irreducibles with the prescribed central character. -/
structure InducingBlock (M : HaarData H) (Q : Submodule ℂ (H → ℂ)) where
  total : LiftedTrace.{y} M Q
  identity : total.lift = 1
  part : total.Label → TestAction.{z} M Q
  resolution : RGroup.Resolution (id : total.Label → total.Label) total.induction.V
    (fun a => (part a).V) total.R
  compatible : ∀ f a i, (total.induction.act f).comp (resolution.inc a i) =
    (resolution.inc a i).comp ((part a).act f)
  pick : total.extension → total.extension
  conjugate : ∀ r, ∃ u : total.Z, IsConj r (u.val * pick r)
  normalized : ∀ r ∈ total.Z, pick r = 1

namespace InducingBlock
variable (B : InducingBlock.{y,z} M Q)

abbrev Label := B.total.Label
abbrev Lift := ↥B.total.lifts

def standard (a : B.Label) (f : Q) : ℂ := operatorTrace ((B.part a).act f)

def pairing (a : B.Label) (r : B.Lift) : ℂ :=
  (Fintype.card B.total.extension : ℂ)⁻¹ * RGroup.trace a (B.pick r.val)

def first : B.Lift := ⟨B.total.lift, Finset.mem_filter.mpr
  ⟨Finset.mem_univ _,B.total.essential⟩⟩

end InducingBlock

/-- Trace of an induced representation with a lift inserted, and inversion
using normalized representatives and counting every essential lift. -/
def StandardFourierStatement : Prop :=
  RGroup.TraceStatement.{0,0,y,z} →
  ∀ {H : Type} [Group H] [TopologicalSpace H] {M : HaarData H}
    {Q : Submodule ℂ (H → ℂ)} (B : InducingBlock.{y,z} M Q),
    (∀ r f, B.total.atLift r f = ∑ a, RGroup.trace a r⁻¹ * B.standard a f) ∧
    (∀ r : B.Lift, RGroup.Essential B.total.Z B.total.χ (B.pick r.val)) ∧
    (∀ a f, B.standard a f =
      ∑ r : B.Lift, B.pairing a r * B.total.atLift (B.pick r.val) f) ∧
    (∀ a (r : B.Lift), B.pick r.val = 1 → 0 < B.pairing a r) ∧
    B.pick B.first.val = 1

end Langlands.Stabilization.Global
