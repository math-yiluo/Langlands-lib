import Langlands.Stabilization.Local.Weighted.Expansions.FibreComparison
import Langlands.Stabilization.Local.Weighted.Expansions.RegularRestriction
import Langlands.Stabilization.Local.Weighted.TransferFibresStatement

/-! # From class comparisons to the ordinary and system-dependent integral identities -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M}

/-- Generation on each stable fibre, modulo the equisingular subspace. For
III.7.5 only expansions without exceptional parameters are used. -/
def SpanningExpansions (U : ComparisonDomain) (C : ComparisonInputs t L)
    (laws : DescentLaws.{0}) (D : C.E.Fibres) (allowExceptions : Bool) : Prop :=
  ∀ i c, ((D i).over c).map (C.E.levi i).transfer.dualMap ≤
    equisingularSupport L ⊔ Submodule.span ℂ {v | ∃ V : FibreExpansion U C laws i (D i) c,
      (allowExceptions = true ∨ ∀ j, ¬ V.exceptional j) ∧ (C.E.levi i).transfer.dualMap V.δ.val = v}

/-- The conditional reduction of III.7.4 and the reduction via the untwisted
regular theorem in III.7.5. Both include comparison on the individual fibres. -/
def FamilyComparisonStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (t : LocalTriplet X) (L : SourceLevi X M) (laws : DescentLaws.{0}),
    (∀ (U : ComparisonDomain) (C : ComparisonInputs t L) (D : C.E.Fibres),
      LocalInductionHypotheses (ComparisonAssertion U) t L → C.expands →
      EndoscopicWeightedIdentityRegular C → SpanningExpansions U C laws D true →
      (∀ i c (V : FibreExpansion U C laws i (D i) c), V.Compares) ∧
      C.onFibres D ∧ EndoscopicWeightedIdentity C) ∧
    ∀ (P : SystemDomain) (C : ComparisonInputsB t L) (D : C.E.Fibres),
      (∀ B i c (V : FibreExpansion (SystemDomain.rows P) (C.atSystem B) laws i (D i) c),
        (∀ j, ¬ V.exceptional j) → V.Compares) ∧
      (LocalInductionHypotheses (SystemDomain.assertion P) t L →
        (∀ B, (C.atSystem B).expands) → (∀ B, HasRegularModel (C.atSystem B)) →
        (∀ B, SpanningExpansions (SystemDomain.rows P) (C.atSystem B) laws D false) →
        (∀ B, (C.atSystem B).onFibres D) ∧ EndoscopicWeightedIdentityB C)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.SpanningExpansions
#check Langlands.Stabilization.Local.Weighted.Expansions.FamilyComparisonStatement
