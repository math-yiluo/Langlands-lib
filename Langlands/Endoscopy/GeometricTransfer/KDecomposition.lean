import Langlands.Endoscopy.GeometricTransfer.KRayInversion
import Langlands.Endoscopy.GeometricTransfer.ArchChamber
import Langlands.Endoscopy.GeometricTransfer.JetInduction

/-! # Geometric transfer at a real K-space fiber from regular matching and descent -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.KDiagram.Fibers
open SimultaneousTransfer RealCusp
open scoped RealStable ArchOrbital.Chamber

variable {K : MW.KSpace} {C : KOrbital.Data K} {Z : KDiagram C} {s : K.points}
  (F : Z.Fibers s) (L : ∀ e, KOrbital.I C →L[ℂ] (Z.upper e).SI) (H : F.Matching L)
  (h : F.Compatible)

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
attribute [local instance] KDiagram.finiteAut

/-- The sum of irrelevant inductions, inductions of distributions with zero
mean, and differences of two inductions of a common fixed distribution. -/
def inducedRelations [Fintype Z.E] := (F.restrictions h).inductionRelations F.extendedDist F.irrelevantDist

theorem inducedRelations_eq [Fintype Z.E] : F.inducedRelations h = F.relations h :=
  (F.restrictions h).inductionRelations_eq F.extendedDist F.irrelevantDist

/-- The measured transfer pairing, surjectivity with the induction kernel,
and the expansion into transfers from individual elliptic data. -/
def Decomposition [Fintype Z.E] : Prop :=
  Function.Surjective (F.transferGeom L H) ∧
  LinearMap.ker (F.transferGeom L H) = F.inducedRelations h ∧
  (∀ d : F.sourceDist.Space, ∃ a : ∀ e, (F.extendedDist (Z.top e)).Space,
    d = ∑ e, F.individual L H e (a e)) ∧
  ∀ (a : ∀ e, (F.extendedDist (Z.top e)).Space) (x : MeasuredSource C),
    F.sourcePair (F.transferGeom L H a) x = ∑ e, F.stablePair e (a e) (Z.measuredTests L x e)

variable {R : ∀ e i, (C i).Rows (Z.upper e).E}
  {D : Type} (charts : D → (KOrbital.invariant C).Chamber)
  (hS : ∀ d (v : (charts d).Ω), ((charts d).ray v).Over (KOrbital.locus (KOrbital.stableClass K s)))
  (full : ∀ x, (∀ d n, RayJet.homogeneous ((charts d).extend x) n = 0) →
    (KOrbital.invariant C).localize (KOrbital.locus (KOrbital.stableClass K s)) x = 0)
  (data : ∀ d (v : (charts d).Ω), F.RayData R ((charts d).ray v))

/-- Directions detecting the local jet, using regular representatives only on
open patches of the chamber charts. -/
def directionsOfChambers (ht : ∀ e, (Z.rows R e).IsTransfer (L e).toLinearMap) : F.Directions L :=
  ArchOrbital.Chamber.directions charts hS full (fun d v => (data d v).inversion L ht)

universe t
variable {F L} {A : Coordinates.{0,0,0,t} Z.diagram (Z.rows R)}
  {B : A.Tori} {patches : Set A.Patch}
  {G : Layers Z.diagram} {U : Z.diagram.source.Q →ₗ[ℂ] Z.diagram.Extended}

include charts hS full data in
/-- Descent with grading controls the image on tests. The same matching rows,
used along regular chamber directions, yield the distribution decomposition. -/
theorem decomposition_of_descent [Fintype Z.E]
    (ha : A.Descent B patches)
    (hrep : ∀ a j, Z.Presents R (A.row a j) (fun i => A.orbit (A.rep ⟨a, i⟩)) (A.matrix a) j)
    (ht : ∀ e, (Z.rows R e).IsTransfer (L e).toLinearMap)
    (comp : G.Comparison (Z.tests L).toLinearMap U)
    (covered : Z.diagram.Covered) (hs : G.SourceGrading) (hl : G.TargetLeading)
    (hp : G.ProperDetection) (hq : G.ProperLifting)
    (fil : Z.diagram.JetFiltration F.extended F.irrelevant) :
    Z.MeasuredImage L ∧ F.Decomposition L H h := by
  obtain ⟨_, im, measured⟩ := KDiagram.image_of_descent ha (Z.rows_of_presents R A hrep)
    ht comp covered hs hl hp hq
  let P := F.directionsOfChambers L charts hS full data ht
  exact ⟨measured, F.transferGeom_surjective L H (F.localTests_injective L H P),
    (F.transferGeom_kernel L H h fil covered im.2.1).trans (F.inducedRelations_eq h).symm,
    F.exists_sum L H P, F.transferGeom_pairing L H⟩

end Langlands.Endoscopy.GeometricTransfer.KDiagram.Fibers
