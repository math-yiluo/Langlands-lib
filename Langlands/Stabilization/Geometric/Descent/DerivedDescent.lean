import Langlands.Stabilization.Geometric.Descent.DerivedProjection
import Langlands.Stabilization.Geometric.Descent.DerivedLift

/-! # Stable descent with the lower derived comparisons discharged -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

open CentralPeriod GeometricRange TrivialQuotient

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)}
    {G H Q : GlobalKGroup F} {M : CoefficientSystem.{0,0,0,0} F}
    {P : DerivedSystem M} {W : M.Resolved} {I : Set (EllipticCase.{0,0,0,0} F)}

theorem InductionHypothesis.below (ih : InductionHypothesis G I)
    (hl : StrictlySmaller H G) : InductionHypothesis H I := by
  intro e he h
  apply ih e he
  left
  intro i j
  let k := Classical.choice H.nonempty
  rcases h with h | h
  · exact (h i k).trans (hl k j)
  · exact (h.2.2.1 i k).trans_lt (hl k j)

namespace DerivedPair

variable {Z : GlobalCentralTorus G} {ζ : Z.Character} {T : GeometricTests ζ S}
    {A : DistributionBasis ζ S T} {h : G.toMultipleGroup.IsQuasiSplit}
    {J : DerivedPair P A h}

/-- Two projected expansions at the identity on one extension, together
 with the input to invariant Levi transport on the two pullbacks. -/
structure LiftData (W : M.Resolved) (I : Set (EllipticCase.{0,0,0,0} F))
    (J : DerivedPair P A h) where
  ext : J.Extension
  sc : ext.H.toMultipleGroup.SimplyConnectedDerived
  dimension : ∀ i, (ext.H.component i).derivedDimension = (G.component (ext.l.index i)).derivedDimension
  left : ext.left.transport.HasLeviExpansion ext.l W.b
  right : ext.right.transport.HasLeviExpansion ext.l W.b
  varyLeft : ext.left.basis.LocalVariation elliptic
  varyRight : ext.right.basis.LocalVariation elliptic
  dataLeft : ∀ a, Nonempty (IdentityData W I ext.left.pair a)
  dataRight : ∀ a, Nonempty (IdentityData W I ext.right.pair a)

namespace LiftData

variable (L : LiftData W I J)

theorem induction (ih : InductionHypothesis G I) : InductionHypothesis L.ext.H I := by
  intro e he hs
  rcases hs with hs | hs
  · apply ih e he
    left
    intro i j
    obtain ⟨k, rfl⟩ := L.ext.l.bijective.surjective j
    rw [← L.dimension]
    exact hs i k
  · exact (hs.1 L.ext.quasi).elim

include L in
theorem compares (ht : InvariantLeviTransportStatement) (hM : M.Inputs)
    (ih : InductionHypothesis G I) : J.Compares W :=
  L.ext.compares ht L.left L.right
    (compares_of_identity hM (L.induction ih) L.sc L.varyLeft L.dataLeft)
    (compares_of_identity hM (L.induction ih) L.sc L.varyRight L.dataRight)

end LiftData
end DerivedPair

variable {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.ΔE} {B : StableBase A e}
    {C : CoefficientFamilies.{0,0,0,0} A} {R : QuotientChoices Q}

namespace StableSum

variable (Y : StableSum W C B)

/-- View the same stable sum at a specified occurrence of the ambient
 setting. The rational classes and all descendant choices are unchanged. -/
def atSetting (t : (⟨G, q.globalKernel, χ, S, T, A⟩ : GeometricSetting F) ∈ M.settings) :
    StableSum W (M.families ⟨_, t⟩ (W.b ⟨_, t⟩)) B where
  ambient := ⟨⟨_, t⟩, rfl⟩
  choice := Y.choice
  rep := Y.rep
  term := Y.term

theorem atSetting_iff (t : (⟨G, q.globalKernel, χ, S, T, A⟩ : GeometricSetting F) ∈ M.settings) :
    (Y.atSetting t).QuotientFormula R ↔ Y.QuotientFormula R := by
  have he := congrArg (fun c => c.bEll ⟨B.i, B.ambient⟩ e) (families_of_mem Y.ambient t)
  exact and_congr_right fun _ => iff_of_eq (congrArg (· = ∑ᶠ d, Y.quotientSummand R d) he.symm)

/-- Period and grouping hypotheses at the target. Each contributing
 descendant carries identity data on an extension, with no coefficient
 comparison required as part of the data. -/
structure NoncentralData (I : Set (EllipticCase.{0,0,0,0} F)) (R : QuotientChoices Q) where
  level : Levels (G.component B.i).G
  good : HyperspecialOutside S level
  trivial : χ.TrivialOnBoundedOutside S
  m : (B.period good trivial).Volume
  volume : LiftVolume m
  tests : GeometricTests (globalCharacter G) S
  basis : DistributionBasis (globalCharacter G) S tests
  reduction : CharacterReduction M volume basis A
  covered : reduction.aux.Covered W.b I
  periods : reduction.aux.InvariantPeriods m W.b
  variation : VariesAway q A (CharacterReduction.liftable volume basis A)
  derived : DerivedSystem M
  pairs : (Y.atSetting reduction.tgt).DerivedPairs derived
  expansion : reduction.SeparatedExpansion ((Y.atSetting reduction.tgt).derivedOrbits pairs) R
    (CharacterReduction.liftable volume basis A)
  lifts : ∀ d hd, Nonempty (DerivedPair.LiftData W I (pairs d hd))

namespace NoncentralData

variable {Y} (D : Y.NoncentralData I R)

include D in
/-- The strict dimension argument and the two lifted comparisons at one
 supply every application of (2.12) in the noncentral quotient formula. -/
theorem quotient (ht : InvariantLeviTransportStatement) (hdim : DescendantDimensionStatement.{0})
    (hM : M.Inputs) (ih : InductionHypothesis G I)
    (hsc : G.toMultipleGroup.SimplyConnectedDerived)
    (ha : A.admissibleΔE e) (hn : ¬ CentralΔE q A e) : Y.QuotientFormula R := by
  apply (Y.atSetting_iff D.reduction.tgt).mp
  apply D.expansion.noncentral hM ih D.covered D.periods hsc D.variation ha hn hdim
  intro d hd hs
  obtain ⟨L⟩ := D.lifts d hd
  exact L.compares ht hM (ih.below hs)

include D in
theorem formula (ht : InvariantLeviTransportStatement) (hdim : DescendantDimensionStatement.{0})
    (hM : M.Inputs) (ih : InductionHypothesis G I)
    (hsc : G.toMultipleGroup.SimplyConnectedDerived)
    (ha : A.admissibleΔE e) (hn : ¬ CentralΔE q A e) (hc : Y.QuotientComparison R) : Y.Formula :=
  (StableSum.quotientFormula_iff hc).mp (D.quotient ht hdim hM ih hsc ha hn)

end NoncentralData
end StableSum
end Langlands.Stabilization.Geometric.Descent
