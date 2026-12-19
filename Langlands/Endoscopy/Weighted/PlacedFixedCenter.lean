import Langlands.Endoscopy.Weighted.DualTorusPlacement
import Langlands.Endoscopy.Weighted.FixedCenterCharacters
import Langlands.Endoscopy.Nonstandard.AnnihilatorIndex

/-! # Character equations for a fixed centre in an ambient dual torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard FixedCenterCharacters

namespace DualTorusPlacement

variable {D E : BasedDatum.{0,0,0}} {Γ : Type*} [Group Γ]
    (i : DualTorusPlacement D E) (s : Γ →* basedAutomorphisms E.datum E.base)

/-- Integral coroot and fixed point equations in ambient coordinates. -/
def fixedEquations : AddSubgroup D.Y :=
  ((Submodule.span ℤ {z | ∃ (γ : Γ) (y : E.Y), z = y - (s γ).val.coweightEquiv.symm y} ⊔
    E.datum.corootSpan ℤ).toAddSubgroup).comap i.characters

/-- All ambient characters restricted to the connected fixed centre. -/
def fixedRestriction : D.Y →+ X E ((basedAutomorphisms E.datum E.base).subtype.comp s) :=
  (restrict E ((basedAutomorphisms E.datum E.base).subtype.comp s)).comp i.characters

/-- Evaluation on restricted characters in the original torus. -/
def fixedEvaluation : TorusPoints (X E ((basedAutomorphisms E.datum E.base).subtype.comp s)) →*
    DualTorus D where
  toFun t := t.comp (i.fixedRestriction s).toMultiplicative
  map_one' := rfl
  map_mul' _ _ := rfl

end DualTorusPlacement

/-- The full fixed centre is the annihilator of the integral equations.
The saturated equations give its identity component with its integral
character lattice, including central directions. -/
def PlacedFixedCenterStatement {D E : BasedDatum.{0,0,0}} {Γ : Type*} [Group Γ]
    (i : DualTorusPlacement D E) (s : Γ →* basedAutomorphisms E.datum E.base) : Prop :=
  i.center = latticeAnnihilator ((E.datum.corootSpan ℤ).toAddSubgroup.comap i.characters) ∧
  i.fixedCenter s = latticeAnnihilator (i.fixedEquations s) ∧
  latticeSaturation (i.fixedEquations s) = (i.fixedRestriction s).ker ∧
  Function.Surjective (i.fixedRestriction s) ∧ Function.Injective (i.fixedEvaluation s) ∧
  (i.fixedEvaluation s).range = dualNeutral D (i.fixedCenter s)

end Langlands.Endoscopy.Weighted
