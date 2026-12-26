import Langlands.Endoscopy.Classification.LateComparison
import Langlands.TraceFormula.L2Factorization.FiniteClauses

/-! # Finite-place terms of an irreducible summand of the automorphic L² space -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.IsotypicTrace Langlands.TraceFormula.L2Factorization
open Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis

namespace Langlands.Endoscopy.Classification

universe g r

namespace LocalGroup

variable (L : LocalGroup.{g}) (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    [∀ w : FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr w))]
    (P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) [CompleteSpace P]
    (hP : Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG) P)
    (v : FinitePlace F) (e : L.X ≃ₜ* PlaceGroupPoints F G (.inr v))

/-- The right action on the summand, restricted to the specified local group. -/
abbrev summandAt : L.X →* (P →L[ℂ] P) :=
  (restrictAction (Rb F G hG) P (summand_invariant F G hG P hP)).comp
    ((ofPlace F G (.inr v)).comp e.toMonoidHom)

/-- An admissible irreducible label together with an embedding of its chosen
model into the given irreducible automorphic summand at the given place. -/
structure AutomorphicTerm where
  label : L.Irr.{g,r}
  inclusion : (L.model label).representation.IntertwiningMap
    (toRepresentation (L.summandAt F G hG P hP v e))
  inj : Function.Injective inclusion

variable {L F G hG P hP v e}

/-- Keep the actual summand, its Hilbert form and the same embedding. -/
def AutomorphicTerm.toDiscreteTerm
    (T : L.AutomorphicTerm.{g,r} F G hG P hP v e) : L.DiscreteTerm.{g,r,0} where
  label := T.label
  space := P
  action := toRepresentation (L.summandAt F G hG P hP v e)
  form := { toInnerProductCore := InnerProductSpace.toCore
            invariant := fun y => summand_restrict_inner F G hG P hP (ofPlace F G (.inr v) (e y)) }
  inclusion := T.inclusion
  inj := T.inj

end LocalGroup

/-- The finite-place factor exists, has a unique label, and gives the local
character in the trace of every trace-class product with a commuting operator. -/
def AutomorphicTermStatement : Prop :=
  ∀ (L : LocalGroup.{g}) [SecondCountableTopology L.X]
    (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    [∀ w : FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr w))]
    (P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) [CompleteSpace P]
    (hP : Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG) P)
    (v : FinitePlace F) (e : L.X ≃ₜ* PlaceGroupPoints F G (.inr v)),
    let σ := L.summandAt F G hG P hP v e
    ∃ T : L.AutomorphicTerm.{g,r} F G hG P hP v e,
      (∀ T' : L.AutomorphicTerm.{g,r} F G hG P hP v e, T'.label = T.label) ∧
      ∃ C : (P →L[ℂ] P) → ℂ, ∀ (f : SchwartzBruhat L.X) (X Y : P →L[ℂ] P),
        (∀ x, X x = ∫ y, f y • σ y x ∂L.haar) →
        (∀ y x, Y (σ y x) = σ y (Y x)) →
        IsTraceClass (X ∘L Y) →
        operatorTrace (X ∘L Y) = L.theta T.toDiscreteTerm.label f * C Y

end Langlands.Endoscopy.Classification
