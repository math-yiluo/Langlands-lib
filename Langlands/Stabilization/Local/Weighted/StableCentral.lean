import Langlands.Stabilization.Local.Weighted.StableLocalization
import Langlands.Stabilization.Local.Weighted.EquisingularComparison
import Langlands.Stabilization.Local.Weighted.Expansions.StableRow
import Langlands.Stabilization.Local.Weighted.Expansions.Rigidity

/-! # The stable central expansion tested on the kernel of stable orbital evaluation -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Endoscopy.Weighted.LogGerm Expansions
open scoped Endoscopy.SimultaneousTransfer.PointInstances

abbrev StabilityDomain :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M}, StableInputs t L → Prop

def StabilityAssertion (P : StabilityDomain) : LocalAssertions :=
  fun t L => ∀ S : StableInputs t L, P S → StableWeightedStability S

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M}

/-- The orbital filter on regular points above the parameter value `c`. -/
def StableClassParameter.atClass (D : StableClassParameter M) (c : D.T) : Filter M.tests.Index :=
  Endoscopy.Weighted.classFilter (sourceTests M.d D.P).index c

abbrev StableClassParameter.inputs (D : StableClassParameter M) (R : StableSource M) (c : D.T) :=
  stableFibre (D.atClass c) (sourceRows M R)

/-- A contribution from a strictly larger proper Levi. The coefficient is
already induced to this Levi and takes stable geometric values there. -/
structure StableMiddle (P : StabilityDomain) (S : StableInputs t L) (I : Type) where
  levi : Intermediate L
  larger : Set.range L.L.chart.j ⊂ Set.range levi.upper.L.chart.j
  rows : StableInputs t levi.upper
  selected : P rows
  ambient : rows.ambient = S.ambient
  coefficient : Torus F I → stableSourceGeom levi.Y rows.levi

/-- Split central coordinates and the ambient row in the expansion of II.3.7.
The pairing of an induced distribution with a test uses the actual constant term. -/
structure StableCentralChart (S : StableInputs t L) (D : StableClassParameter M) (c : D.T)
    (laws : DescentLaws.{0}) where
  I : Type
  [finite : Fintype I]
  z : Torus F I →* centralPoints M.G
  fixed : ∀ a, rationalPoints.map M.α.hom (z a).val = (z a).val
  measures : ∀ a, CentralTranslation.Measures M (z a)
  walls : Finset (I → ℤ)
  nonzero : 0 ∉ walls
  d : Torus F I → ℝ
  radius : IsRadius d
  bound : ∃ b : ℝ, 0 < b ∧ ∀ᶠ a in 𝓝 1, d a ≤ b * coordinateRadius a
  generic : ∀ᶠ a in 𝓝 (1 : Torus F I), (∀ α ∈ walls, eval α a ≠ 1) →
    EquisingularClass L true (CentralTranslation.move (z a).val (D.fibre c))
  N : ℕ
  denominator : 0 < N
  row : StableRow.{0,0,0,0,0,0} (D.atClass c) (sourceRows M S.levi) F N I (WeilAt F)
  positive : 0 < row.n
  test : X.tests.Q →ₗ[ℂ] Module.Dual ℂ (geometricAt M.tests (D.atClass c) ⧸
    orbitalAnn (D.atClass c) row.r)
  pairing : ∀ f (v : geometricAt M.tests (D.atClass c)),
    test f ((orbitalAnn (D.atClass c) row.r).mkQ v) = v.val (L.constant laws f)

attribute [instance] StableCentralChart.finite

variable {S : StableInputs t L} {D : StableClassParameter M} {c : D.T} {laws : DescentLaws.{0}}

namespace StableCentralChart

variable (A : StableCentralChart S D c laws)

/-- Stable image assertion of III.7.6(i) on this input and row. -/
def Lifts (v : D.inputs S.levi c) : Prop :=
  ∀ J ∈ A.row.indices none, A.row.sigma J v ∈ LinearMap.range
    (stableCoefficient (D.atClass c) (sourceRows M S.levi) A.row.r (rationalU F A.N A.row.S A.row.n J))

def top (v : D.inputs S.levi c) (f : X.tests.Q) : Germ (atOne F A.I) ℂ :=
  ∑ J ∈ A.row.indices none, A.row.evaluate J (A.test f) (A.row.sigma J v)

def translated (v : D.inputs S.levi c) (a : Torus F A.I) : Dist M.tests :=
  (CentralTranslation.invariantMap (A.measures a)).dualMap v.val

end StableCentralChart

/-- II.3.7 after separating the terms at the two extreme Levi spaces. -/
structure StableDevelopment (P : StabilityDomain) (S : StableInputs t L) (B : LocalSystemB X)
    (D : StableClassParameter M) (c : D.T) (laws : DescentLaws.{0}) (v : D.inputs S.levi c) where
  chart : StableCentralChart S D c laws
  lifts : chart.Lifts v
  H : Type
  [finite : Fintype H]
  middle : H → StableMiddle P S chart.I
  expansion : ∀ f, ∃ g,
    Equivalent chart.walls chart.d (fun a => S.integral B (chart.translated v a) f) g ∧
    germ F chart.I g = germ F chart.I (fun _ => S.integral B v.val f) + chart.top v f +
      ∑ i, germ F chart.I fun a => (middle i).rows.integral B ((middle i).coefficient a).val f

attribute [instance] StableDevelopment.finite

namespace StableInputs

def RegularStability (S : StableInputs t L) (B : LocalSystemB X) : Prop :=
  MeasuredStability M X S.ambient (regularGeom L ⊓ stableDual M.tests (sourceRows M S.levi))
    (S.integral B)

def Equisingular (S : StableInputs t L) (B : LocalSystemB X) : Prop :=
  EquisingularExpansion L true (stableRow M.tests (sourceRows M S.levi)) {S.integral B}

def ConstantStable (S : StableInputs t L) (laws : DescentLaws.{0}) : Prop :=
  ∀ f ∈ stableKernel X.tests (sourceRows X S.ambient),
    L.constant laws f ∈ stableKernel M.tests (sourceRows M S.levi)

def Developments (S : StableInputs t L) (P : StabilityDomain) (D : StableClassParameter M)
    (laws : DescentLaws.{0}) (B : LocalSystemB X) : Prop :=
  ∀ c (v : D.inputs S.levi c), v.val ∈ stableSourceOver M S.levi (D.fibre c) → v.val ≠ 0 →
    Nonempty (StableDevelopment P S B D c laws v)

end StableInputs

end Langlands.Stabilization.Local.Weighted
