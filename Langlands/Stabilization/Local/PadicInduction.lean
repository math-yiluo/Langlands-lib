import Langlands.Stabilization.Local.Weighted.TransferFibresStatement
import Langlands.Stabilization.Local.Weighted.SourceStabilityStatement
import Mathlib.Order.Preorder.Finite

/-! # The geometric induction hypotheses in MW X.3.5 and X.7.1 at a finite place -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.PadicInduction

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Weighted
open HarmonicAnalysis Endoscopy.Weighted.OrbitalGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances

/-- Finite rational orbit support, with regularity tested in the Levi alone. -/
def RegularInput {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (M : SourceSpace F) (T : Dist M.tests) : Prop :=
  ∃ R : Set (rationalPoints M.G), R.Finite ∧
    (∀ r ∈ R, ∃ S : SemisimpleModel M.α r, IsTorus (identityComponent S.Z)) ∧
    T ∈ onSet (A := M.tests) (schwartzBruhatSubmodule (rationalPoints M.G)).subtype id
      {x | ∃ r ∈ R, (rationalTwist M.α).IsConjugate ⊤ r x}

/-- The regular comparison used in the hypotheses on p. 1164. -/
def RegularAssertion (P : ComparisonDomain) : LocalAssertions :=
  @fun _ _ _ _ _ _ _ M t L => ∀ C : ComparisonInputs t L, P C → ∀ T, RegularInput M T →
    ∀ f, C.E.integral C.stable T f = C.invariant.integral T f

/-- All Levi spaces in every proper ambient Levi, with restricted character. -/
def Proper (A : LocalAssertions) {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G : SourceSpace F) : Prop :=
  ∀ {N : SourceSpace F} (D : SourceLevi G N), ¬ IsIso (D.L.levi ≫ D.L.incl) →
    ∀ (s : LocalTriplet N) {R : SourceSpace F} (B : SourceLevi N R), A s B

/-- Strict enlargements of the fixed Levi inside the same ambient space. -/
def Fixed (A : LocalAssertions) {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G M : SourceSpace F}
    (t : LocalTriplet G) (L : SourceLevi G M) : Prop :=
  ∀ {N : SourceSpace F} (D : SourceLevi G N),
    Set.range L.L.chart.j ⊂ Set.range D.L.chart.j → A t D

/-- The separate outer induction of II.1.1 used in the singular passage. -/
def Earlier (A : LocalAssertions) {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G : SourceSpace F}
    (t : LocalTriplet G) : Prop :=
  ∀ {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K] {Y N : SourceSpace K}
    (s : LocalTriplet Y), TripletPrior s.kind s.dimSC t.kind t.dimSC →
      ∀ B : SourceLevi Y N, A s B

/-- The named regular-to-singular input of II–V recalled at X.7.7. -/
def SingularPassage (P : ComparisonDomain) : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G M : SourceSpace F}
    {t : LocalTriplet G} {L : SourceLevi G M} (C : ComparisonInputs t L), P C →
    LocalInductionHypotheses (ComparisonAssertion P) t L →
    EndoscopicWeightedIdentityRegular C → EndoscopicWeightedIdentity C

/-- Compatibility between containment of images and charts of intermediate Levis. -/
def ChartsAbove {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G M : SourceSpace F}
    (L : SourceLevi G M) : Prop :=
  ∀ {N : SourceSpace F} (D : SourceLevi G N),
    Set.range L.L.chart.j ⊂ Set.range D.L.chart.j →
    Set.range D.L.chart.j = Set.univ ∨
      ∃ Y : Intermediate L, Set.range Y.upper.L.chart.j = Set.range D.L.chart.j

/-- At every selected row the two expansions are available for the individual
nonzero transfers, with a choice of stable semisimple fibres. -/
def Developments (P : ComparisonDomain) (laws : DescentLaws.{0}) : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G M : SourceSpace F}
    {t : LocalTriplet G} {L : SourceLevi G M} (C : ComparisonInputs t L), P C →
    LocalInductionHypotheses (ComparisonAssertion P) t L →
      C.expands ∧ ∃ D : C.E.Fibres, FibreDevelopments P C laws D

/-- The strongly regular conclusion of the local step at every enlargement,
including the initial Levi. Both geometric hypotheses here are regular. -/
def RegularSteps (P : ComparisonDomain) {F : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] {G M : SourceSpace F}
    (t : LocalTriplet G) (L : SourceLevi G M) : Prop :=
  ∀ {N : SourceSpace F} (D : SourceLevi G N),
    Set.range L.L.chart.j ⊆ Set.range D.L.chart.j →
    Proper (RegularAssertion P) G → Fixed (RegularAssertion P) t D →
      ∀ C : ComparisonInputs t D, P C → EndoscopicWeightedIdentityRegular C

/-- Compare the domains, obtain the singular passage from III.7.4, and perform
the descending induction on the interval above a given Levi. -/
def Statement : Prop :=
  (TransferFibresLaws → ∀ (P : ComparisonDomain) (laws : DescentLaws.{0}),
    Developments P laws → SingularPassage P) ∧
  (SourceStabilityLaws.{0} → ∀ (P : ComparisonDomain)
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G M : SourceSpace F}
    (t : LocalTriplet G) (L : SourceLevi G M),
    (∀ T : Dist M.tests, (T ∈ regularGeom L → RegularInput M T) ∧
      (RegularInput M T → T ∈ sourceGeom M)) ∧
    (Proper (ComparisonAssertion P) G → Proper (RegularAssertion P) G) ∧
    (Fixed (ComparisonAssertion P) t L → Fixed (RegularAssertion P) t L) ∧
    (SingularPassage P → Earlier (ComparisonAssertion P) t →
      ChartsAbove L → InvariantInputs L →
      (Fixed (RegularAssertion P) t L → Fixed (ComparisonAssertion P) t L) ∧
      (Proper (ComparisonAssertion P) G → RegularSteps P t L →
        ∀ {N : SourceSpace F} (D : SourceLevi G N),
        Set.range L.L.chart.j ⊆ Set.range D.L.chart.j → ComparisonAssertion P t D)))

end Langlands.Stabilization.Local.PadicInduction
