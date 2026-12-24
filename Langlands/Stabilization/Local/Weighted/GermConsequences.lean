import Langlands.Stabilization.Local.Weighted.CentralComparison
import Langlands.Stabilization.Local.Weighted.StableCentral
import Langlands.Stabilization.Local.Weighted.GermComparison

/-! # The two germ assertions on semisimple fibres -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M}

/-- A stable semisimple class equipped with the two local finiteness inputs. -/
structure GermCentre (M : SourceSpace F) where
  param : StableClassParameter M
  c : param.T
  inhabited : (param.fibre c).Nonempty
  orbits : OrbitRepresentatives M.α (param.fibre c)
  finite : FiniteDimensional ℂ (LocalTests M.tests
    (regularNear M.tests (sourceTests M.d param.P).index {c}))

namespace GermCentre

abbrev index (D : GermCentre M) := (sourceTests M.d D.param.P).index

abbrev distributions (D : GermCentre M) := sourceOver M (D.param.fibre D.c)

def Contains (U : GermCentre X) (L : SourceLevi X M) (D : GermCentre M) : Prop :=
  MapsTo L.L.chart.j (D.param.fibre D.c) (U.param.fibre U.c)

def near (D : GermCentre M) (H : Submodule ℂ (Dist M.tests)) : Filter (Dist M.tests) :=
  nearIn M.tests D.index {D.c} H

abbrev ordinary (D : GermCentre M) := shalikaProjection M.tests D.index {D.c}

/-- The ordinary Levi contribution, the sum `P` over strictly intermediate
Levi spaces and the top term `g`. -/
def Expansion (D : GermCentre M) (U : GermCentre X) (H : Submodule ℂ (Dist M.tests))
    (I P g : Dist M.tests →ₗ[ℂ] Dist X.tests) : Prop :=
  WeightedExpansion M.tests X.tests (D.near H) U.index {U.c} I (I.comp D.ordinary + P) g

end GermCentre

def stableEquisingularSupport (L : SourceLevi X M) (R : StableSource M) :
    Submodule ℂ (Dist M.tests) :=
  equisingularSupport L ⊓ stableDual M.tests (sourceRows M R)

/-- MW II.2.7 on the equisingular domain, including the support of the common germ. -/
def EndoscopicGermIdentity (L : SourceLevi X M) (D : GermCentre M) (U : GermCentre X)
    (gE g : Dist M.tests →ₗ[ℂ] Dist X.tests) : Prop :=
  ∀ᶠ x in D.near (equisingularSupport L), gE x = g x ∧ g x ∈ U.distributions

/-- MW II.2.4 on the stable equisingular domain. -/
def StableGermValues (S : StableInputs t L) (D : GermCentre M) (U : GermCentre X)
    (g : Dist M.tests →ₗ[ℂ] Dist X.tests) : Prop :=
  ∀ᶠ δ in D.near (stableEquisingularSupport L S.levi),
    g δ ∈ stableSourceOver X S.ambient (U.param.fibre U.c)

/-- Selection of lower pairs of endoscopic and ordinary germ representatives. -/
abbrev GermPairDomain :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M}, ComparisonInputs t L →
    GermCentre M → GermCentre X → (Dist M.tests →ₗ[ℂ] Dist X.tests) →
    (Dist M.tests →ₗ[ℂ] Dist X.tests) → Prop

abbrev StableGermDomain :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M}, StableInputs t L → LocalSystemB X →
    GermCentre M → GermCentre X → (Dist M.tests →ₗ[ℂ] Dist X.tests) → Prop

def GermPairAssertion (Q : GermPairDomain) : LocalAssertions :=
  fun t L => ∀ (C : ComparisonInputs t L) D U gE g,
    GermCentre.Contains U L D → Q C D U gE g → EndoscopicGermIdentity L D U gE g

def StableGermAssertion (Q : StableGermDomain) : LocalAssertions :=
  fun t L => ∀ (S : StableInputs t L) B D U g,
    GermCentre.Contains U L D → Q S B D U g → StableGermValues S D U g

/-- One intermediate summand in II.2.8. The upper rows are compared at
a larger Levi and the lower germs at a prior triplet. -/
structure GermPairTerm (P : ComparisonDomain) (Q : GermPairDomain)
    (t : LocalTriplet X) (L : SourceLevi X M) (D : GermCentre M) where
  levi : Intermediate L
  larger : range L.L.chart.j ⊂ range levi.upper.L.chart.j
  rows : ComparisonInputs t levi.upper
  selected : P rows
  triplet : LocalTriplet levi.Y
  prior : TripletPrior triplet.kind triplet.dimSC t.kind t.dimSC
  lower : ComparisonInputs triplet levi.lower
  target : GermCentre levi.Y
  contains : target.Contains levi.lower D
  gE : Dist M.tests →ₗ[ℂ] Dist levi.Y.tests
  g : Dist M.tests →ₗ[ℂ] Dist levi.Y.tests
  germs : Q lower D target gE g
  restrict : equisingularSupport L ≤ equisingularSupport levi.lower

/-- One intermediate summand in II.2.9 with compatible stable rows. -/
structure StableGermTerm (P : StabilityDomain) (Q : StableGermDomain)
    (S : StableInputs t L) (D : GermCentre M) where
  levi : Intermediate L
  larger : range L.L.chart.j ⊂ range levi.upper.L.chart.j
  rows : StableInputs t levi.upper
  selected : P rows
  ambient : rows.ambient = S.ambient
  triplet : LocalTriplet levi.Y
  prior : TripletPrior triplet.kind triplet.dimSC t.kind t.dimSC
  lower : StableInputs triplet levi.lower
  system : LocalSystemB levi.Y
  compatible : lower.ambient = rows.levi
  target : GermCentre levi.Y
  contains : target.Contains levi.lower D
  g : Dist M.tests →ₗ[ℂ] Dist levi.Y.tests
  germ : Q lower system D target g
  restrict : stableEquisingularSupport L S.levi ≤ stableEquisingularSupport levi.lower lower.levi

end Langlands.Stabilization.Local.Weighted
