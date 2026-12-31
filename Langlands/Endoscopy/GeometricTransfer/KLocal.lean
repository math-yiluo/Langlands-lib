import Langlands.Endoscopy.GeometricTransfer.KDiagram
import Langlands.Endoscopy.GeometricTransfer.KJet
import Langlands.Endoscopy.GeometricTransfer.JetRestriction

/-! # Localizing the real simultaneous transfer diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.KDiagram
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable

variable {K : MW.KSpace} {C : KOrbital.Data K} (Z : KDiagram C)

/-- The action on stable tests, with its continuity. -/
def action (i : Z.Plus) (g : Z.aut i) : (Z.stable i).SI →L[ℂ] (Z.stable i).SI :=
  ⟨g.val.toLinearMap, Z.cont i g⟩

/-- Closed coefficient systems for a prescribed source support and the stable sets
for the extended pairs and the irrelevant restrictions. The default support is
the geometric semisimple class, expressed by `KOrbital.stableClass`. -/
structure Fibers (s : K.points) (O : Set K.points := KOrbital.stableClass K s) where
  U : ∀ i, Set (Z.stable i).points
  V : ∀ e r, Set (Z.auxiliary e r).points
  reps : ∀ i, OrbitRepresentatives (K.θ i) (KOrbital.part O i)
  source : ArchOrbital.Coefficients.{0,0,0,0} (KOrbital.invariant C)
    (KOrbital.locus O)
  stable : ∀ i, ArchOrbital.Coefficients.{0,0,0,0} (Z.stable i).orbital ((Z.stable i).locus (U i))
  aux : ∀ e r, ArchOrbital.Coefficients.{0,0,0,0} (Z.auxiliary e r).orbital
    ((Z.auxiliary e r).locus (V e r))

namespace Fibers
variable {Z} {s : K.points} {O : Set K.points} (F : Z.Fibers s O)

abbrev extended (i : Z.diagram.Plus) : JetModel (Z.diagram.stable i).Q := (F.stable i).model
abbrev irrelevant (e : Z.diagram.E) (r : Z.diagram.Irrelevant e) :
    JetModel (Z.diagram.auxiliary e r).Q := (F.aux e r).model

abbrev extendedDist (i : Z.diagram.Plus) : (F.extended i).Distributions :=
  KOrbital.stableDist (F.U i) (F.stable i) (Z.stable i).dh

abbrev irrelevantDist (e : Z.diagram.E) (r : Z.diagram.Irrelevant e) :
    (F.irrelevant e r).Distributions :=
  KOrbital.stableDist (F.V e r) (F.aux e r) (Z.auxiliary e r).dh

abbrev sourceDist : F.source.model.Distributions :=
  KOrbital.sourceDist C O F.reps F.source

/-- Induction and changes of identification preserve the indicated supports. -/
structure Compatible : Prop where
  relevant : ∀ e r (d : (Z.stable (Z.pair e r)).stableOver (F.U (Z.pair e r))),
    d.val.comp (Z.restrict e r) ∈ (Z.upper e).stableOver (F.U (Z.top e))
  irrelevant : ∀ e r (d : (Z.auxiliary e r).stableOver (F.V e r)),
    d.val.comp (Z.auxRestrict e r) ∈ (Z.upper e).stableOver (F.U (Z.top e))
  action : ∀ i (g : Z.aut i) (d : (Z.stable i).stableOver (F.U i)),
    d.val.comp (Z.action i g) ∈ (Z.stable i).stableOver (F.U i)

set_option maxHeartbeats 1100000 in
/-- These support conditions give all the local maps used by the equations. -/
def restrictions (h : F.Compatible) : Z.diagram.JetRestrictions F.extended F.irrelevant where
  restrict e r := (F.stable (Z.pair e r)).descend (Z.restrict e r) (h.relevant e r)
  aux e r := (F.aux e r).descend (Z.auxRestrict e r) (h.irrelevant e r)
  action i g := (F.stable i).descend (Z.action i g) (h.action i g)
  restrict_loc _ _ _ := rfl
  aux_loc _ _ _ := rfl
  action_loc _ _ _ := rfl

variable (L : ∀ e, KOrbital.I C →L[ℂ] (Z.upper e).SI)

/-- Normalized matching and semisimple parameters for the individual transfers. -/
structure Matching where
  continuous : ∀ e g, Continuous (fun p => ArchIntegrals.stable (Z.upper e).S (Z.upper e).W
    (Z.upper e).k (Z.upper e).T p g)
  component : ∀ e i, (C i).supportData (KOrbital.part O i)
    (F.U (Z.top e)) ((L e).comp (KOrbital.inject C i))

variable (H : F.Matching L)

/-- Local test transfer assembled on the elliptic coordinates. -/
def localTests : F.source.model.Space →L[ℂ] (∀ e, (F.extended (Z.top e)).Space) :=
  ContinuousLinearMap.pi fun e => KOrbital.jetTransfer C O
    (F.U (Z.top e)) (F.stable (Z.top e)) (L e) (H.continuous e) (H.component e)

theorem tests_commute (x : KOrbital.I C) :
    Z.diagram.localTuple F.extended (Z.tests L x) = F.localTests L H (F.source.model.loc x) := rfl

abbrev MeasuredFamily := ∀ e, (Z.upper e).measuredOver (F.U (Z.top e))

variable [Fintype Z.E]

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

/-- The measured transfer over the prescribed source support. -/
def transferGeom :=
  Z.diagram.jetSum (W := F.extended) (P := F.source.model) F.extendedDist F.sourceDist
    (F.localTests L H)

omit [Fintype Z.E] in
theorem source_eval (d : F.sourceDist.Space) (x : KOrbital.I C) :
    F.sourceDist.eval d x = (KOrbital.distCoord C ↥(KOrbital.geomOver C O) d).val x := rfl

omit [Fintype Z.E] in
theorem extended_eval (i : Z.Plus) (d : (F.extendedDist i).Space) (x : (Z.stable i).SI) :
    (F.extendedDist i).eval d x = ((Z.stable i).distCoord (F.U i) d).val x := rfl

theorem transferGeom_surjective (hinj : Function.Injective (F.localTests L H)) :
    Function.Surjective (F.transferGeom L H) :=
  Z.diagram.jetSum_surjective (W := F.extended) (P := F.source.model) F.extendedDist F.sourceDist (F.localTests L H) hinj

attribute [local instance] KDiagram.finiteAut

/-- Each local equation has its own measured distribution space. -/
abbrev relationDomain (k : Z.diagram.Equation) :=
  (Z.diagram.equationDistributions (W := F.extended) (U := F.irrelevant)
    F.extendedDist F.irrelevantDist k).Space

/-- The measured transpose of one occurrence equation. -/
def relation (h : F.Compatible) (k : Z.diagram.Equation) :=
  Z.diagram.jetRelation (W := F.extended) (U := F.irrelevant)
    F.extendedDist F.irrelevantDist (F.restrictions h).equation k

theorem transferGeom_kernel (h : F.Compatible) (fil : Z.diagram.JetFiltration F.extended F.irrelevant)
    (cov : Z.diagram.Covered) (image : LinearMap.range (Z.tests L).toLinearMap = Z.diagram.projected) :
    LinearMap.ker (F.transferGeom L H) = ⨆ k, LinearMap.range (F.relation h k) :=
  (F.restrictions h).kernel (P := F.source.model) F.extendedDist F.irrelevantDist F.sourceDist fil
    cov (Z.tests L).toLinearMap image (F.localTests L H) (F.tests_commute L H)

end Fibers
end Langlands.Endoscopy.GeometricTransfer.KDiagram
