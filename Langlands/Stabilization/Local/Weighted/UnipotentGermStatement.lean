import Langlands.Stabilization.Local.Weighted.GermConsequences
import Langlands.Stabilization.Local.Weighted.TransferFibres

/-! # Weighted Shalika germs at the identity from the unipotent integral assertions -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

/-- Restriction of the induction assertion on the upper rows to the
unipotent subspace of each Levi. -/
def UnipotentAgreement (P : ComparisonDomain) : LocalAssertions :=
  fun {_F} _ _ _ _ _ {X M} t L => ∀ C : ComparisonInputs t L, P C →
    MeasuredAgreement M X (sourceOver M {1}) (C.E.integral C.stable) C.invariant.integral

def UnipotentStability (P : StabilityDomain) : LocalAssertions :=
  fun {_F} _ _ _ _ _ {X M} t L => ∀ S : StableInputs t L, P S → ∀ B : LocalSystemB X,
    MeasuredStability M X S.ambient (stableSourceOver M S.levi {1}) (S.integral B)

/-- Each equisingular rational class belongs to an equisingular stable
class of the given parameter. -/
def EquisingularSaturation {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (L : SourceLevi X M) (D : StableClassParameter M) : Prop :=
  ∀ O, EquisingularClass L false O → ∃ c, O ⊆ D.fibre c ∧ EquisingularClass L true (D.fibre c)

def UnipotentGermLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (t : LocalTriplet X) (L : SourceLevi X M) (D : GermCentre M) (U : GermCentre X),
    D.param.fibre D.c = {1} → U.param.fibre U.c = {1} → U.Contains L D →
    (∀ R : StableSource M, stableSourceOver M R {1} = D.param.inputs R D.c ∧
      (EquisingularSaturation L D.param → stableEquisingularSupport L R ≤
        ⨆ c, ⨆ _ : EquisingularClass L true (D.param.fibre c),
          stableSourceOver M R (D.param.fibre c))) ∧
    (∀ (C : ComparisonInputs t L) (P : ComparisonDomain) (Q : GermPairDomain),
      C.expands → EndoscopicWeightedIdentityRegular C →
      MeasuredAgreement M X (sourceOver M {1}) (C.E.integral C.stable) C.invariant.integral →
      LocalInductionHypotheses (UnipotentAgreement P) t L →
      LocalInductionHypotheses (GermPairAssertion Q) t L →
      ∀ (H : Type) [Fintype H] (m : H → GermPairTerm P Q t L D),
        (∀ i, (m i).target.param.fibre (m i).target.c = {1}) →
        ∀ gE g, D.Expansion U (equisingularSupport L) (C.E.integral C.stable)
          (∑ i, ((m i).rows.E.integral (m i).rows.stable).comp (m i).gE) gE →
        D.Expansion U (equisingularSupport L) C.invariant.integral
          (∑ i, (m i).rows.invariant.integral.comp (m i).g) g →
        EndoscopicGermIdentity L D U gE g) ∧
    ∀ (S : StableInputs t L) (B : LocalSystemB X) (P : StabilityDomain) (Q : StableGermDomain),
      EquisingularSaturation L D.param → S.Equisingular B → S.RegularStability B →
      (∀ v : D.param.inputs S.levi D.c, S.integral B v.val ∈ stableDual X.tests (sourceRows X S.ambient)) →
      LocalInductionHypotheses (UnipotentStability P) t L →
      LocalInductionHypotheses (StableGermAssertion Q) t L →
      ∀ (H : Type) [Fintype H] (m : H → StableGermTerm P Q S D),
        (∀ i, (m i).target.param.fibre (m i).target.c = {1}) →
        ∀ g, D.Expansion U (stableEquisingularSupport L S.levi) (S.integral B)
          (∑ i, ((m i).rows.integral B).comp (m i).g) g →
        StableGermValues S D U g

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.UnipotentGermLaws
