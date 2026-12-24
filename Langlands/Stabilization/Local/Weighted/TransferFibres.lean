import Langlands.Stabilization.Local.Weighted.CentralComparison

/-! # Stable semisimple fibres on the Levi data of a comparison -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {L : SourceLevi X M} {t : LocalTriplet X}

/-- A parameter separating stable semisimple classes downstairs on an auxiliary
space, with rational orbit finiteness on each Jordan fibre. -/
structure StableFibres (Y : StableSpace F) where
  T : Type
  [topology : TopologicalSpace T]
  [zeroDim : ZeroDimensionalSpace T]
  [hausdorff : T2Space T]
  Q : StableParameter Y.E T
  invariant : ∀ g y, Q.value ((rationalTwist Y.θ).conj g y) = Q.value y
  jordan : JordanParameter Y.θ Q.value
  classes : ∀ s t, TwistedSemisimple Y.θ s → TwistedSemisimple Y.θ t →
    (Q.value s = Q.value t ↔ geometricConjugate Y.θ s t)
  reps : ∀ c : T, OrbitRepresentatives Y.θ {s | TwistedSemisimple Y.θ s ∧ Q.value s = c}

attribute [instance] StableFibres.topology StableFibres.zeroDim StableFibres.hausdorff

/-- Stable geometric distributions over one value of the parameter. -/
def StableFibres.over {Y : StableSpace F} (D : StableFibres Y) (c : D.T) :
    Submodule ℂ (Dist Y.tests) :=
  stableOver Y {s | TwistedSemisimple Y.θ s ∧ D.Q.value s = c}

abbrev LeviTransfers.Fibres (E : LeviTransfers L) := ∀ i, StableFibres (E.levi i).Y

/-- The sum of the individual images, allowing only one fibre at a time. -/
def LeviTransfers.fibreSpan (E : LeviTransfers L) (D : E.Fibres) : Submodule ℂ (Dist M.tests) :=
  ⨆ i, ⨆ c, ((D i).over c).map (E.levi i).transfer.dualMap

/-- Compare the individual integral before summing over Levi data. -/
def ComparisonInputs.onFibres (C : ComparisonInputs t L) (D : C.E.Fibres) : Prop :=
  ∀ i c, ∀ δ ∈ (D i).over c, (C.E.ambient i).individual (C.stable i) δ =
    C.invariant.integral ((C.E.levi i).transfer.dualMap δ)

def ComparisonInputs.expands (C : ComparisonInputs t L) : Prop :=
  EquisingularExpansion L false M.tests.eval {C.E.integral C.stable, C.invariant.integral}

/-- A nonzero individual transfer has the two expansions and nonmaximal
comparison at its semisimple support. -/
def FibreDevelopments (P : ComparisonDomain) (C : ComparisonInputs t L)
    (laws : DescentLaws.{0}) (D : C.E.Fibres) : Prop :=
  ∀ i c, ∀ δ ∈ (D i).over c, (C.E.levi i).transfer.dualMap δ ≠ 0 →
    (C.E.levi i).transfer.dualMap δ ∈ comparisonGenerators P C laws

/-- The comparison rows obtained by fixing the system in II.1.16(ii). -/
def ComparisonInputsB.atSystem (C : ComparisonInputsB t L) (B : LocalSystemB X) :
    ComparisonInputs t L where
  invariant := C.inner.invariant B
  E := C.E
  stable := C.variant B
  descends := C.descends B

/-- Select the families for which system-dependent comparison is asserted. -/
abbrev SystemDomain :=
  ∀ {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K] {A N : SourceSpace K}
    {u : LocalTriplet A} {R : SourceLevi A N}, ComparisonInputsB u R → Prop

/-- Restrict intermediate terms to specializations of the selected families. -/
def SystemDomain.rows (P : SystemDomain) : ComparisonDomain :=
  fun {_K} _ _ _ _ _ {A _N u R} C =>
    ∃ (E : ComparisonInputsB u R) (B : LocalSystemB A), P E ∧ E.atSystem B = C

def SystemDomain.assertion (P : SystemDomain) : LocalAssertions :=
  fun t L => ∀ C : ComparisonInputsB t L, P C → EndoscopicWeightedIdentityB C

end Langlands.Stabilization.Local.Weighted
