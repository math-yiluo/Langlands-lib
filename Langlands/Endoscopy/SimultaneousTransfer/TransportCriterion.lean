import Langlands.Endoscopy.SimultaneousTransfer.CosetCriterion
import Langlands.Endoscopy.SimultaneousTransfer.GenericFamilies

/-! # The singular indicator criterion from normalizer transport and reverse branches -/
noncomputable section
universe u v w v' z z'
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
open Langlands.GroupScheme HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] (Z : LocalFamily.{u,w} F)
local notation "R" => normDensity.laws
local notation "d" => normDensity.laws.toDescentLaws

/-- The branch data for lifting cuspidal targets and the cycle tests for inversion.
No forward transfer of source functions is included. -/
structure ReverseBranches where
  T : Type z
  [topology : TopologicalSpace T]
  [hausdorff : T2Space T]
  [compact : LocallyCompactSpace T]
  [zeroDim : ZeroDimensionalSpace T]
  chart : Z.ClassChart T
  coherent : Z.X.D.Coherent
  compat : Z.Compatible
  cycles : Z.CycleTests
  patches : chart.BranchPatches d

attribute [instance] ReverseBranches.topology ReverseBranches.hausdorff
  ReverseBranches.compact ReverseBranches.zeroDim

variable {Z}
namespace ReverseBranches
variable (B : Z.ReverseBranches.{u,w,z})

def parameter : OrbitParameter Z.X.α B.T := ⟨B.chart.source, B.chart.continuous, B.chart.invariant⟩

include B in
theorem inversion : (Z.diagram d).EllipticInversion (Z.rows d) :=
  Z.inversion_of_blocks d B.coherent (R).conjugacy (Z.blocks_of_characterRows B.cycles.characters)

theorem comparison : (Z.diagram d).LocalComparison (Z.rows d) (B.chart.label d) :=
  B.chart.comparison d B.coherent (R).conjugacy (B.patches.germs B.compat)

end ReverseBranches

namespace Transitions
variable (D : Z.Transitions.{u,v,w})

/-- Tower charts, source extension patches and normalizer transport to each
representative with reverse branches at both levels. -/
structure TransportPatches where
  ambient : D.family.ReverseBranches.{u,w,z}
  tower : D.family.LeviTowers
  source : tower.SourceCharts
  target : tower.TargetCharts
  extension : tower.PatchesAtElliptic ambient.coherent d ambient.parameter
  proper : ∀ p ∈ tower.reps, ∃ M : LocalFamily.{u,w} F, Nonempty (M.ReverseBranches.{u,w,z'}) ∧
    Nonempty (EllipticTransport.{u,v,w,v'} D p M tower)

namespace TransportPatches
variable {D} (B : D.TransportPatches.{u,v,w,v',z,z'})

abbrev grading : D.family.Grading := B.tower.chartGrading B.ambient.coherent d

def representative (p : Z.Proper) (hp : p ∈ B.grading.reps) :
    D.CosetComparison.{u,v,w,z'} B.ambient.coherent B.grading R p := by
  let M := (B.proper p hp).choose
  let A : M.ReverseBranches.{u,w,z'} := (B.proper p hp).choose_spec.1.some
  let T : EllipticTransport.{u,v,w,v'} D p M B.tower := (B.proper p hp).choose_spec.2.some
  exact { M := M
          C := (T.charts R B.ambient.coherent).cosets leviSemisimpleDescent B.source hp A.coherent
          solutions := T.solutionComparison R B.source hp A.coherent
          inv := A.inversion
          Ω := A.chart.locus
          π := A.chart.label d
          compare := A.comparison }

theorem sourceGeometry : B.grading.SourceGeometry :=
  (B.tower.withDegree.withWeyl B.ambient.coherent).sourceGeometry d
    (B.source.incidence leviSemisimpleDescent B.ambient.coherent)

theorem targetGeometry : B.grading.TargetGeometry d :=
  (B.tower.withDegree.withWeyl B.ambient.coherent).targetGeometry d
    (B.target.incidence leviSemisimpleDescent B.ambient.coherent _)

theorem germs : B.grading.SourceGerms B.ambient.parameter :=
  B.grading.germs_of_patches B.ambient.parameter R B.ambient.coherent
    (B.source.patches leviSemisimpleDescent B.extension)

/-- Injectivity on the entire domain of elliptic solutions, even before
addressing transfer at singular sources. -/
theorem injective (lower : ∀ p ∈ B.grading.reps, ∀ i : Z.pairFiber p,
    (Z.lower p i.val i.property).SliceVariation) :
    Function.Injective (D.family.domainProjection R B.ambient.compat) :=
  B.grading.domainProjection_injective R B.ambient.compat
    (B.grading.sourceSeparation_of_geometry R B.sourceGeometry)
    (D.genericDetection_of_cosets B.ambient.coherent B.grading R B.representative lower)
    B.ambient.inversion

theorem nonarchimedean_iff (lower : ∀ p ∈ B.grading.reps, ∀ i : Z.pairFiber p,
    (Z.lower p i.val i.property).SliceVariation) (var : ∀ e, (Z.main e).SliceVariation) :
    NonarchimedeanStatement (D.family.diagram d) (D.family.rows d) ↔
      ∀ e, LocalIndicators (Z.main e).singularSources (· ∈ (Z.main e).solvableTests) :=
  D.nonarchimedean_iff_of_cosets B.ambient.coherent B.grading R B.ambient.compat B.representative
    lower B.sourceGeometry B.targetGeometry B.germs B.ambient.inversion B.ambient.comparison var

/-- Surjectivity from top existence alone given the geometric and reverse patches. -/
theorem surjective (top : Z.TopExists) :
    Function.Surjective (D.family.domainTransfer R B.ambient.compat) :=
  B.grading.domainTransfer_surjective R B.ambient.compat
    (B.grading.sourceLifting_of_germs R (show D.family.TopExists from top)
      B.sourceGeometry.finite B.germs)
    (B.grading.targetLeading_of_geometry R B.targetGeometry)
    (D.genericLifting_of_cosets B.ambient.coherent B.grading R B.ambient.compat B.representative)
    B.ambient.comparison

include B in
theorem test_range (top : Z.TopExists)
    (lower : ∀ p i (hi : Z.label i = some p), (Z.lower p i hi).SliceVariation)
    (g : Z.AuxiliaryTests) : D.family.compatibleTests g ↔
      ∃ f : SchwartzBruhat (rationalPoints Z.X.G), Z.matchesTests f g ∧ Z.matchesProper f g :=
  (D.family.surjective_iff_test_range R B.ambient.compat lower).mp (B.surjective top) g

variable (top : Z.TopExists) (lower : ∀ p ∈ B.grading.reps, ∀ i : Z.pairFiber p,
    (Z.lower p i.val i.property).SliceVariation)

/-- The linear equivalence with the full family, keeping the proper coordinates. -/
def equiv : Z.X.tests.Q ≃ₗ[ℂ] (D.family.diagram d).simultaneous := by
  let T : D.family.TopExists := top
  let U := (D.family.domainTransfer R B.ambient.compat).comp (D.family.toDomain T)
  apply LinearEquiv.ofBijective U
  constructor
  · intro x y he
    have eq : D.family.toDomain T x = D.family.toDomain T y :=
      B.injective lower (congrArg (D.family.diagram d).projection he)
    exact congrArg Subtype.val eq
  · intro t
    obtain ⟨x, hx⟩ := B.surjective top t
    exact ⟨x.val, hx⟩

theorem top_solves (x : Z.X.tests.Q) (e : Z.Ell) :
    (Z.main e).rows.Solves x ((B.equiv top lower x).val (Z.top e)) :=
  D.family.domainTransfer_solves R B.ambient.compat (D.family.toDomain top x) e

theorem constant_solves (x : Z.X.tests.Q) (p : Z.Proper) (i : Z.Plus)
    (hi : Z.label i = some p) (var : (Z.lower p i hi).SliceVariation) :
    (Z.lower p i hi).rows.Solves ((Z.sourceLevi p).constant d x) ((B.equiv top lower x).val i) :=
  D.family.simultaneous_lower R B.ambient.compat (t := B.equiv top lower x)
    (B.top_solves top lower x) p i hi var

end TransportPatches
end Transitions
end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
