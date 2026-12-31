import Langlands.Endoscopy.GeometricTransfer.KClassFiber
import Langlands.Endoscopy.GeometricTransfer.KDecomposition
import Langlands.Endoscopy.GeometricTransfer.ChamberAtlas

/-! # Real geometric transfer from chamber charts and raw matching -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer
open SimultaneousTransfer RealCusp
open scoped RealStable ArchOrbital.Chamber

namespace ArchOrbital.Chamber
variable (A : ArchOrbital.{0,0,0}) (S : Set A.X)

/-- A finite family of chambers with a common smooth parameter and a complete
stage controlled by the orbital derivatives in those chambers. -/
structure Presentation where
  D : Type
  [finite : Finite D]
  charts : D → A.Chamber
  [dim : ∀ d, FiniteDimensional ℝ (charts d).E]
  E : Type
  [add : AddCommGroup E]
  [moduleE : Module ℂ E]
  [uniform : UniformSpace E]
  [t1 : T1Space E]
  [uniformAdd : IsUniformAddGroup E]
  [smul : ContinuousSMul ℂ E]
  [countable : FirstCountableTopology E]
  [complete : CompleteSpace E]
  stage : E →L[ℂ] A.Q
  ι : Type
  [fi : Fintype ι]
  P : Type
  [norm : NormedAddCommGroup P]
  [space : NormedSpace ℝ P]
  [fd : FiniteDimensional ℝ P]
  r : A.tests.Index → ι → P
  weight : ι → ℕ
  atlas : Atlas charts stage r weight
  parameter : A.SmoothParameter S r

namespace Presentation
attribute [local instance] finite dim add moduleE uniform t1 uniformAdd smul countable complete
  fi norm space fd
variable {A S} (B : Presentation A S)

def coefficients : A.Coefficients S := B.atlas.coefficients B.parameter

theorem ray_over (d : B.D) (v : (B.charts d).Ω) : ((B.charts d).ray v).Over S :=
  B.atlas.ray_over B.parameter d v

theorem detects (x : A.Q) (h : ∀ d n, RayJet.homogeneous ((B.charts d).extend x) n = 0) :
    A.localize S x = 0 := by
  apply B.atlas.injective B.parameter
  rw [map_zero]
  exact (regular_zero B.charts B.ray_over x).mpr h

end Presentation
end ArchOrbital.Chamber

namespace KDiagram.RawMatches
variable {K : MW.KSpace} {C : KOrbital.Data K} {Z : KDiagram C} {s : K.points}
  {R : ∀ e i, (C i).Rows (Z.upper e).E} (H : Z.RawMatches R)
  (F : Z.StableFibers s) (A : F.ClassCharts R) (h : F.Compatible)

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
attribute [local instance] KDiagram.finiteAut

/-- The sum of the transposes constructed from raw component matching. -/
abbrev transferGeom [Fintype Z.E] := F.transferGeom H.transfer (H.matching F A)

variable (B : ArchOrbital.Chamber.Presentation (KOrbital.invariant C)
    (KOrbital.locus (KOrbital.stableSemisimpleClass K s)))
  (data : ∀ d (v : (B.charts d).Ω), F.RayData R ((B.charts d).ray v))

include B data in
theorem surjective [Fintype Z.E] : Function.Surjective (H.transferGeom F A) := by
  let P := F.directionsOfChambers H.transfer B.charts B.ray_over B.detects data H.isTransfer
  exact F.transferGeom_surjective H.transfer (H.matching F A)
    (F.localTests_injective H.transfer (H.matching F A) P)

universe t
variable {X : Coordinates.{0,0,0,t} Z.diagram (Z.rows R)}
  {T : X.Tori} {patches : Set X.Patch}
  {G : Layers Z.diagram} {U : Z.diagram.source.Q →ₗ[ℂ] Z.diagram.Extended}

include B data in
/-- The measured test image and distribution decomposition for the continuous
transfers constructed from the regular equations. -/
theorem decomposition [Fintype Z.E]
    (ha : X.Descent T patches)
    (hrep : ∀ a j, Z.Presents R (X.row a j) (fun i => X.orbit (X.rep ⟨a, i⟩)) (X.matrix a) j)
    (comp : G.Comparison (Z.tests H.transfer).toLinearMap U)
    (covered : Z.diagram.Covered) (hs : G.SourceGrading) (hl : G.TargetLeading)
    (hp : G.ProperDetection) (hq : G.ProperLifting)
    (fil : Z.diagram.JetFiltration F.extended F.irrelevant) :
    Z.MeasuredImage H.transfer ∧ F.Decomposition H.transfer (H.matching F A) h :=
  Fibers.decomposition_of_descent (H.matching F A) h B.charts B.ray_over B.detects data ha hrep
    H.isTransfer comp covered hs hl hp hq fil

end KDiagram.RawMatches
end Langlands.Endoscopy.GeometricTransfer
