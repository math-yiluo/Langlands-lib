import Langlands.Stabilization.Ordinary.Local.InvariantDefectGermExpansion
import Langlands.Stabilization.Ordinary.Local.StableDefectGermExpansion
import Langlands.Stabilization.Ordinary.Local.ProperDatumGermExpansion
import Langlands.Stabilization.Local.Weighted.StableCentral
import Langlands.Stabilization.Local.Weighted.TransferFibres

/-! # Regular-to-singular passage with a choice of expansion at each test -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

noncomputable section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M}

/-- For the chosen test, compare just the restrictions of one pair of top
terms to nearby strongly regular rows. -/
def RegularTopAgreement (C : ComparisonInputs t L) (P : ComparisonDomain) (Q : GermPairDomain)
    (D : GermCentre M) (f : X.tests.Q) : Prop :=
  ∃ (U : GermCentre X) (H : Type) (_ : Fintype H) (m : H → GermPairTerm P Q t L D)
    (gE g : Dist M.tests →ₗ[ℂ] Dist X.tests), PairedGermExpansion C U m gE g ∧
      ∀ᶠ i in regularNear M.tests D.index {D.c} ⊓ 𝓟 L.L.regular,
        gE (M.tests.eval i) f = g (M.tests.eval i) f

/-- The analogous test of one stable top term on the stable rows. -/
def RegularTopVanishing (S : StableInputs t L) (P : StabilityDomain) (Q : StableGermDomain)
    (Z : LocalSystemB X) (D : GermCentre M) (f : X.tests.Q) : Prop :=
  ∃ (U : GermCentre X) (H : Type) (_ : Fintype H) (m : H → StableGermTerm P Q S D)
    (g : Dist M.tests →ₗ[ℂ] Dist X.tests),
    D.Expansion U (stableEquisingularSupport L S.levi) (S.integral Z)
      (∑ i, ((m i).rows.integral Z).comp (m i).g) g ∧
    ∀ᶠ i in regularNear M.tests D.index {D.c} ⊓ 𝓟 L.L.regular,
      g (stableRow M.tests (sourceRows M S.levi) i) f = 0

/-- Allow sums of regular inputs, equisingular and central developments,
and fibres admitting top comparison on the fixed test. -/
def comparisonExpansionSpan (C : ComparisonInputs t L) (P : ComparisonDomain) (Q : GermPairDomain)
    (f : X.tests.Q) : Submodule ℂ (Dist M.tests) :=
  regularGeom L ⊔
    (⨆ _ : C.expands, equisingularSupport L ⊔
      ⨆ laws : DescentLaws.{0}, Submodule.span ℂ (comparisonGenerators P C laws)) ⊔
    ⨆ D : GermCentre M, ⨆ _ : RegularTopAgreement C P Q D f, D.distributions

/-- A single central development suffices to include its stable input.
The centre and the system are part of the development. -/
def stableExpansionSpan (S : StableInputs t L) (P : StabilityDomain) (Q : StableGermDomain)
    (Z : LocalSystemB X) (f : X.tests.Q) : Submodule ℂ (Dist M.tests) :=
  (regularGeom L ⊓ stableDual M.tests (sourceRows M S.levi)) ⊔
    (⨆ _ : S.Equisingular Z,
      (⨆ O, ⨆ _ : EquisingularClass L true O, stableSourceOver M S.levi O) ⊔
      Submodule.span ℂ {δ | ∃ (laws : DescentLaws.{0}) (p : StableClassParameter M)
        (c : p.T) (v : p.inputs S.levi c), S.ConstantStable laws ∧
        v.val ∈ stableSourceOver M S.levi (p.fibre c) ∧
        Nonempty (StableDevelopment P S Z p c laws v) ∧ v.val = δ}) ⊔
    ⨆ D : GermCentre M, ⨆ _ : RegularTopVanishing S P Q Z D f,
      stableSourceOver M S.levi (D.param.fibre D.c)

end

/-- Testwise recovery by linear combinations, including the individual
Levi datum formula on all stable inputs whose transfers are covered. -/
def GermCentrePassageStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M},
    (∀ (C : ComparisonInputs t L) (P : ComparisonDomain) (Q : GermPairDomain),
      LocalInductionHypotheses (ComparisonAssertion P) t L →
      LocalInductionHypotheses (GermPairAssertion Q) t L → EndoscopicWeightedIdentityRegular C →
      (∀ f, ∀ δ ∈ comparisonExpansionSpan C P Q f, weightedDefect C δ f = 0) ∧
      (∀ i, ∀ δ ∈ stableGeom (C.E.levi i).Y, ∀ f,
        (C.E.levi i).transfer.dualMap δ ∈ comparisonExpansionSpan C P Q f →
        properDatumIntegral C.invariant (C.E.ambient i) (C.stable i) δ f = 0) ∧
      ((∀ f, sourceGeom M ≤ comparisonExpansionSpan C P Q f) → EndoscopicWeightedIdentity C)) ∧
    ∀ (S : StableInputs t L) (P : StabilityDomain) (Q : StableGermDomain),
      LocalInductionHypotheses (StabilityAssertion P) t L →
      LocalInductionHypotheses (StableGermAssertion Q) t L →
      (∀ Z, S.RegularStability Z) →
      let K := stableKernel X.tests (sourceRows X S.ambient)
      (∀ Z, ∀ f ∈ K, ∀ δ ∈ stableExpansionSpan S P Q Z f, S.integral Z δ f = 0) ∧
      ((∀ Z, ∀ f ∈ K, stableSourceGeom M S.levi ≤ stableExpansionSpan S P Q Z f) →
        StableWeightedStability S)

end Langlands.Stabilization.Ordinary.Local
