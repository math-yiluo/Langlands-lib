import Langlands.Endoscopy.GeometricTransfer.ArchClassPartition
import Langlands.Endoscopy.GeometricTransfer.KClassFiber
import Langlands.Endoscopy.GeometricTransfer.KLocalSum

/-! # Splitting measured K-space transfer over the stable semisimple target classes -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable

namespace RealStable

/-- Distinct realized semisimple parameters for a prescribed union of stable classes. -/
structure Classes (Y : RealStable) (U : Set Y.points) where
  Q : Type
  [qn : NormedAddCommGroup Q]
  [qs : NormedSpace ℝ Q]
  [qf : FiniteDimensional ℝ Q]
  values : Set Q
  [fin : Fintype values]
  target : ArchIntegrals.TargetFibers Y.E Y.W Q values U
  image : target.value '' U = values
  semisimple : ∀ t ∈ U, TwistedSemisimple Y.θ t
  classify : ∀ t u, TwistedSemisimple Y.θ t → TwistedSemisimple Y.θ u →
    (MW.StableInChart Y.θ t u ↔ target.value t = target.value u)

namespace Classes
attribute [scoped instance] qn qs qf fin
variable {Y : RealStable} {U : Set Y.points} (B : Y.Classes U)

abbrev piece (i : B.values) : Set Y.points := B.target.piece i

theorem piece_class (i : B.values) : ∃ r ∈ U, B.piece i =
    {t | TwistedSemisimple Y.θ t ∧ MW.StableInChart Y.θ r t} := by
  obtain ⟨r, hr, he⟩ := show i.val ∈ B.target.value '' U from B.image.symm ▸ i.prop
  refine ⟨r, hr, Set.ext fun t => and_congr_right fun ht => ?_⟩
  rw [B.classify r t (B.semisimple r hr) ht, he, eq_comm]

theorem partition (t : Y.points) : t ∈ U ↔ ∃! i, t ∈ B.piece i := by
  constructor
  · intro ht
    have hs := B.semisimple t ht
    exact ⟨⟨B.target.value t, (B.target.mem t hs).mp ht⟩, ⟨hs, rfl⟩,
      fun j hj => Subtype.ext hj.2.symm⟩
  · rintro ⟨i, hi, _⟩
    exact B.target.piece_subset i hi

abbrev term (i : B.values) := Y.measuredOver (B.piece i)

/-- Sum over all the classes with the Haar line of the group downstairs. -/
def assemble : (∀ i, B.term i) ≃ₗ[ℂ] Y.measuredOver U :=
  measuredAssembly (B := fun i => ↥(Y.stableOver (B.piece i))) (Y := ↥(Y.stableOver U))
    (B.target.stableSum Y.k Y.T) Y.points

/-- Include the term supported over one stable class. -/
def inject (i : B.values) : B.term i →ₗ[ℂ] Y.measuredOver U :=
  B.assemble.toLinearMap.comp (LinearMap.single ℂ B.term i)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 600000 in
theorem assemble_eq (d : ∀ i, B.term i) : B.assemble d = ∑ i, B.inject i (d i) := by
  change B.assemble d = ∑ i, B.assemble (Pi.single i (d i))
  rw [← map_sum, Finset.univ_sum_single]

theorem eval_assemble (d : ∀ i, B.term i) (x : Y.SI) :
    (Y.distCoord U (B.assemble d)).val x = ∑ i, (Y.distCoord (B.piece i) (d i)).val x := by
  unfold assemble distCoord
  rw [measuredAssembly_coord, ArchIntegrals.TargetFibers.stableSum_apply]

theorem eval_inject (i : B.values) (d : B.term i) (x : Y.SI) :
    (Y.distCoord U (B.inject i d)).val x = (Y.distCoord (B.piece i) d).val x := by
  change (Y.distCoord U (B.assemble (Pi.single i d))).val x = _
  rw [B.eval_assemble, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, LinearEquiv.map_zero]
    rfl
  · simp

end Classes
end RealStable

namespace KDiagram.Fibers
open scoped RealStable.Classes
variable {K : MW.KSpace} {C : KOrbital.Data K} {Z : KDiagram C} {s : K.points}
  {R : ∀ e i, (C i).Rows (Z.upper e).E} (F : Z.StableFibers s) (A : F.ClassCharts R)

/-- Use the chart on the component of the given source representative. -/
def classes (e : Z.E) : (Z.upper e).Classes (F.U (Z.top e)) := by
  let _ := (C s.1).affine
  let _ := (C s.1).affineHom
  let _ := (C s.1).finiteType
  let _ := (C s.1).norm
  let _ := (C s.1).normedSpace
  let _ := (C s.1).charts
  let _ := (A e s.1).pn
  let _ := (A e s.1).ps
  let _ := (A e s.1).qn
  let _ := (A e s.1).qs
  let B := (A e s.1).fiber
  exact {
    Q := (A e s.1).Q
    qf := (A e s.1).qf
    values := (A e s.1).chart.tgt '' F.U (Z.top e)
    fin := B.finite_image.fintype
    target := B.fibers
    image := rfl
    semisimple := fun t ht => ((B.target_iff t).mp ht).1
    classify := B.classes }

variable (B : ∀ e, (Z.stable (Z.top e)).Classes (F.U (Z.top e)))
  (L : ∀ e, KOrbital.I C →L[ℂ] (Z.upper e).SI) (H : F.Matching L)

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

theorem extended_inject (j : Z.Plus) (D : (Z.stable j).Classes (F.U j)) (i : D.values)
    (d : D.term i) (x : (Z.stable j).SI) :
    (F.extendedDist j).eval (D.inject i d) x =
      ((Z.stable j).distCoord (D.piece i) d).val x :=
  (F.extended_eval j (D.inject i d) x).trans (D.eval_inject i d x)

/-- The measured summand for one datum and one realized stable class. -/
def classTransfer (e : Z.E) (i : (B e).values) :
    (B e).term i →ₗ[ℂ] F.sourceDist.Space :=
  (F.individual L H e).comp ((B e).inject i)

theorem classTransfer_eval (e : Z.E) (i : (B e).values)
    (d : (B e).term i) (x : KOrbital.I C) :
    F.sourceDist.eval (F.classTransfer B L H e i d) x =
      ((Z.stable (Z.top e)).distCoord ((B e).piece i) d).val (L e x) := by
  rw [classTransfer, LinearMap.comp_apply, F.individual_eval]
  exact F.extended_inject (Z.top e) (B e) i d (L e x)

variable [Fintype Z.E]

theorem transferGeom_classes (d : ∀ e i, (B e).term i) :
    F.transferGeom L H (fun e => (B e).assemble (d e)) =
      ∑ e, ∑ i, F.classTransfer B L H e i (d e i) := by
  rw [F.transferGeom_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [(B e).assemble_eq, map_sum]
  rfl

theorem exists_class_sum (hinj : Function.Injective (F.localTests L H)) (δ : F.sourceDist.Space) :
    ∃ d : ∀ e i, (B e).term i, δ = ∑ e, ∑ i, F.classTransfer B L H e i (d e i) := by
  obtain ⟨u, rfl⟩ := F.transferGeom_surjective L H hinj δ
  refine ⟨fun e => (B e).assemble.symm (u e), ?_⟩
  rw [← F.transferGeom_classes]
  exact congrArg (F.transferGeom L H) (funext fun e => ((B e).assemble.apply_symm_apply (u e)).symm)

end KDiagram.Fibers
end Langlands.Endoscopy.GeometricTransfer
