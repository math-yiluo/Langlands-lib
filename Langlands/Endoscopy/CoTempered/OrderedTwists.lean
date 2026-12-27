import Langlands.Endoscopy.CoTempered.RationalAubertOppositeInductionTransfer
import Langlands.Endoscopy.GenericIntertwining.LeftNormalized
import Langlands.GroupScheme.Rational.SplitTorusRootNegationProof
import Langlands.Representation.Aubert.General.RationalOppositeChamber
import Langlands.Representation.Aubert.General.RationalLeviCharacterDensity

/-! # Generic twists on a concrete opposite parabolic -/

noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Endoscopy.CoTempered
open GroupScheme Aubert.General Aubert.General.RationalPointFamily
open GenericIntertwining Plancherel
open scoped CategoryTheory.MonObj
universe g r

namespace OrderedTwists

variable {F G : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Group G] [TopologicalSpace G]
  {E : RationalRealization F G} (P : E.OppositeParabolicData)

abbrev reversed := oppositeIndex E.chart.i E.chart.ν
  (neg_mem_relativeRoots_of_isSplitSubtorus E.chart.reductive E.chart.maximal.isSplitSubtorus) P.K

theorem mem_levi (x : G) : x ∈ P.M ↔ E.equiv.symm x ∈ levi E.chart.i (-E.chart.ν) (reversed P) := by
  rw [reversed, levi_oppositeIndex _ _ _ standardCocharacter E.chart.reductive E.chart.maximal
    E.chart.generic P.K P.ζ P.standard, P.mem_M_iff]

/-- The actual Levi viewed in the chamber of the opposite parabolic. -/
abbrev chart : P.M ≃ₜ* levi E.chart.i (-E.chart.ν) (reversed P) :=
  GroupTransport.subgroupEquiv E.equiv.symm (mem_levi P)

abbrev Params : Type g :=
  ↥(unramifiedCharacters (leviRationalNormCharacters E.chart.i (-E.chart.ν) (reversed P)))

abbrev character (χ : Params P) : P.M →* ℂˣ := χ.val.toMonoidHom.comp (chart P).toMonoidHom

abbrev opposite : LeviParabolic P.M :=
  ⟨P.oppositeP, P.oppositeU, P.oppositeDecomp, P.oppositeClosed⟩

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]

def Irreducible (X : SmoothRep.{0,g,max (g+1) r} ℂ P.M) (χ : Params P) : Prop :=
  ((opposite P).toParabolic.ind (twist (character P χ) X.representation)).IsIrreducible

end OrderedTwists

open OrderedTwists

/-- The compact picture is constant on the projected intersection and generic
source irreducibility holds densely in the ordinary character topology. -/
def OrderedTwistsStatement : Prop :=
  ∀ {F G : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {E : RationalRealization F G} (P : E.OppositeParabolicData),
    FirstCountableTopology (Params P) ∧
    (∀ (K : OpenSubgroup G), IsCompact (K : Set G) → ∀ (χ : Params P) (p : P.oppositeP),
      p.val ∈ K → character P χ (P.oppositeDecomp.projection p) = 1) ∧
    ∀ (X : SmoothRep.{0,g,max (g+1) r} ℂ P.M), X.IsIrreducible → X.IsAdmissible →
      Dense {χ : Params P | OrderedTwists.Irreducible P X χ}

end Langlands.Endoscopy.CoTempered
