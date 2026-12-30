import Langlands.Endoscopy.GeometricTransfer.KFactorPath
import Langlands.Endoscopy.GeometricTransfer.KSupportRows
import Langlands.Endoscopy.GeometricTransfer.ChamberAtlas

/-! # Sampled chamber directions and measured geometric transfer -/

noncomputable section
open Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
namespace Langlands.Endoscopy.GeometricTransfer

namespace ArchOrbital.Chamber
universe u v w
variable {A : ArchOrbital.{u,v,w}} {S : Set A.X} {D : Type} [Finite D]
  {charts : D → A.Chamber} [∀ d, FiniteDimensional ℝ (charts d).E]
  {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] {P : E →L[ℂ] A.Q}
  {f : Filter A.tests.Index} (h : Stage charts P f) (cut : A.Cutoffs S f)
  (hS : ∀ d (v : (charts d).Ω), ((charts d).ray v).Over S)
  {I : Type*} {B : I → ArchOrbital.{u,v,w}}
  {U : ∀ i, Set (B i).X} {L : ∀ i, A.Q →L[ℂ] (B i).Q}

include h cut in
theorem Stage.sampled_injective : Function.Injective (sampled charts hS) := by
  let _ := local_t1 A S
  exact ((h.lifts cut hS).finiteOrder (h.onto cut)).inducing.injective

/-- For each degree use just the finite determining set in each chart. -/
def Stage.directions (h : Stage charts P f) (cut : A.Cutoffs S f)
    (hS : ∀ d (v : (charts d).Ω), ((charts d).ray v).Over S)
    (inv : ∀ p : SampleIndex charts, Ray.Inversion U L ((charts p.2.1).ray p.2.2.val)) :
    Ray.Directions S U L where
  D := SampleIndex charts
  ray p := (charts p.2.1).ray p.2.2.val
  «over» p := hS _ _
  separates := by
    intro x y he
    apply h.sampled_injective cut hS
    funext p
    exact congrFun he (p, p.1)
  inverse := inv

end ArchOrbital.Chamber

namespace KDiagram.Fibers.Matching
open SimultaneousTransfer RealCusp ArchOrbital.Chamber
open scoped RealStable ArchOrbital.Chamber
attribute [local instance] KDiagram.finiteAut
variable {K : MW.KSpace} {C : KOrbital.Data K} {Z : KDiagram C} {s : K.points}
  {F : Z.Fibers s} {L : ∀ e, KOrbital.I C →L[ℂ] (Z.upper e).SI} (H : F.Matching L)

/-- Geometric inputs on one source ray, using the very rows in the support data. -/
structure Paths (v : (KOrbital.invariant C).Ray) where
  J : Type
  [finite : Fintype J]
  e : J → Z.E
  q : ∀ j, (Z.upper (e j)).orbital.Ray
  «over» : ∀ j, (q j).Over ((Z.upper (e j)).locus (F.U (Z.top (e j))))
  δ : ∀ j, ℝ → (Z.rows H.rows (e j)).regular
  target : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, (δ j t).val = (q j).point t
  matrix : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    Z.HasMatrixRows H.rows (fun j => ⟨e j, δ j t⟩) (v.point t)
  factor : ∀ j, RealRoot.FactorPath (fun t => Z.rowFactor H.rows ⟨e j, δ j t⟩ (v.point t))

attribute [instance] Paths.finite
variable {H}

def Paths.ray {v : (KOrbital.invariant C).Ray} (p : H.Paths v) :
    Z.MatrixRay H.rows (fun e => (Z.upper e).locus (F.U (Z.top e))) v :=
  MatrixRay.ofPaths p.e p.q p.«over» p.δ p.target p.matrix p.factor

variable {D : Type} [Finite D] {charts : D → (KOrbital.invariant C).Chamber}
  [∀ d, FiniteDimensional ℝ (charts d).E]
  {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [T1Space E]
  {P : E →L[ℂ] KOrbital.I C} {ι : Type*} [Fintype ι] {k : ι → ℕ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {r : Column K → ι → V} (atlas : Atlas charts P r k)
  (param : (KOrbital.invariant C).SmoothParameter (KOrbital.locus (KOrbital.stableClass K s)) r)
  (paths : ∀ p : SampleIndex charts, H.Paths ((charts p.2.1).ray p.2.2.val))

/-- A separating system of inversion directions on the prescribed class. -/
def directions (atlas : Atlas charts P r k)
    (param : (KOrbital.invariant C).SmoothParameter (KOrbital.locus (KOrbital.stableClass K s)) r)
    (paths : ∀ p : SampleIndex charts, H.Paths ((charts p.2.1).ray p.2.2.val)) : F.Directions L :=
  (atlas.stage param).directions param.cut (atlas.ray_over param)
    (fun p => (paths p).ray.inversion L H.isTransfer)

include atlas param paths in
theorem supported_surjective [Fintype Z.E] :
    Function.Surjective (F.transferGeom L H) :=
  F.transferGeom_surjective L H (F.localTests_injective L H (directions atlas param paths))

universe t
variable {A : Coordinates.{0,0,0,t} Z.diagram (Z.rows H.rows)}
  {B : A.Tori} {patches : Set A.Patch}
  {G : Layers Z.diagram} {U : Z.diagram.source.Q →ₗ[ℂ] Z.diagram.Extended}

include atlas param paths in
/-- Combine sampled inversion with elliptic descent and Levi comparison. -/
theorem decomposition [Fintype Z.E] (h : F.Compatible)
    (ha : A.Descent B patches)
    (hrep : ∀ a j, Z.Presents H.rows (A.row a j) (fun i => A.orbit (A.rep ⟨a, i⟩)) (A.matrix a) j)
    (comp : G.Comparison (Z.tests L).toLinearMap U)
    (covered : Z.diagram.Covered) (hs : G.SourceGrading) (hl : G.TargetLeading)
    (hp : G.ProperDetection) (hq : G.ProperLifting)
    (fil : Z.diagram.JetFiltration F.extended F.irrelevant) :
    Z.MeasuredImage L ∧ F.Decomposition L H h := by
  obtain ⟨_, im, measured⟩ := KDiagram.image_of_descent ha (Z.rows_of_presents H.rows A hrep)
    H.isTransfer comp covered hs hl hp hq
  exact ⟨measured, supported_surjective atlas param paths,
    (F.transferGeom_kernel L H h fil covered im.2.1).trans (F.inducedRelations_eq h).symm,
    F.exists_sum L H (directions atlas param paths), F.transferGeom_pairing L H⟩

end KDiagram.Fibers.Matching
end Langlands.Endoscopy.GeometricTransfer
