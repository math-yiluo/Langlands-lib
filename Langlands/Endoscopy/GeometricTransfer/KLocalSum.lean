import Langlands.Endoscopy.GeometricTransfer.KLocal

/-! # Finite sums of measured geometric transfers -/

noncomputable section
open scoped TensorProduct
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer

namespace JetModel.Distributions
variable {X : Type*} [AddCommGroup X] [Module ℂ X] {P : JetModel X} (A : P.Distributions)

theorem coord_transpose {Y : Type*} [AddCommGroup Y] [Module ℂ Y] {Q : JetModel Y}
    (B : Q.Distributions) (L : P.Space →L[ℂ] Q.Space) (d : B.Space) :
    A.coord (A.transpose B L d) = JetDual.pull L (B.coord d) := A.coord.apply_symm_apply _

variable {ι : Type*} [Fintype ι] {Y : ι → Type*} [∀ i, AddCommGroup (Y i)]
  [∀ i, Module ℂ (Y i)] {W : ∀ i, JetModel (Y i)} (B : ∀ i, (W i).Distributions)
  (L : ∀ i, P.Space →L[ℂ] (W i).Space)

/-- Sum of the transposes of a finite family of local maps. -/
def sumTranspose : (∀ i, (B i).Space) →ₗ[ℂ] A.Space :=
  ∑ i, (A.transpose (B i) (L i)).comp (LinearMap.proj i)

theorem transpose_pi (d : ∀ i, (B i).Space) :
    A.transpose (tuple B) (ContinuousLinearMap.pi L) d = ∑ i, A.transpose (B i) (L i) (d i) := by
  apply A.coord.injective
  refine (A.coord_transpose (tuple B) (ContinuousLinearMap.pi L) d).trans ?_
  rw [map_sum]
  apply ContinuousLinearMap.ext
  intro x
  rw [sum_apply]
  refine (assemble_apply W (fun i => (B i).coord (d i)) (fun i => L i x)).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [A.coord_transpose]
  rfl

theorem transpose_pi_eq : A.transpose (tuple B) (ContinuousLinearMap.pi L) = A.sumTranspose B L := by
  apply LinearMap.ext
  intro d
  rw [A.transpose_pi, sumTranspose, LinearMap.sum_apply]
  rfl

end JetModel.Distributions

namespace KDiagram.Fibers
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable
variable {K : MW.KSpace} {C : KOrbital.Data K} {Z : KDiagram C} {s : K.points}
  (F : Z.Fibers s) (L : ∀ e, KOrbital.I C →L[ℂ] (Z.upper e).SI) (H : F.Matching L)

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000

/-- The individual transfer at the top index `e`. -/
def individual (e : Z.E) : (F.extendedDist (Z.top e)).Space →ₗ[ℂ] F.sourceDist.Space :=
  KOrbital.transferGeom C (KOrbital.stableClass K s)
    (F.U (Z.top e)) (L e) (H.continuous e) (H.component e) (Z.upper e).dh

abbrev localComponent (e : Z.E) : F.source.model.Space →L[ℂ] (F.extended (Z.top e)).Space :=
  KOrbital.jetTransfer C (KOrbital.stableClass K s)
    (F.U (Z.top e)) (F.stable (Z.top e)) (L e) (H.continuous e) (H.component e)

theorem transpose_component (e : Z.E) (d : (F.extendedDist (Z.top e)).Space) :
    F.sourceDist.transpose (Q := F.extended (Z.top e)) (F.extendedDist (Z.top e))
      (F.localComponent L H e) d = F.individual L H e d :=
  DFunLike.congr_fun (KOrbital.transpose_jetTransfer C (KOrbital.stableClass K s) F.reps F.source
    (F.U (Z.top e)) (F.stable (Z.top e)) (L e) (H.continuous e) (H.component e) (Z.upper e).dh) d

variable [Fintype Z.E]

theorem transferGeom_sum (d : ∀ e, (F.extendedDist (Z.top e)).Space) :
    F.transferGeom L H d = ∑ e, F.individual L H e (d e) := by
  have h := F.sourceDist.transpose_pi (W := fun e => F.extended (Z.top e))
    (fun e => F.extendedDist (Z.top e)) (F.localComponent L H) d
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro e _
  exact F.transpose_component L H e (d e)

/-- Evaluation of a measured distribution over the source class. -/
def sourcePair : F.sourceDist.Space →ₗ[ℂ] Module.Dual ℂ (KOrbital.I C ⊗[ℂ] KOrbital.Mes C) :=
  KOrbital.pairing C (D := ↥(KOrbital.atClass C s)) (V := KOrbital.I C)
    ((KOrbital.invariant C).pairMap (KOrbital.atClass C s))

/-- Evaluation with the Haar line of the endoscopic group downstairs. -/
def stablePair (e : Z.E) :
    (F.extendedDist (Z.top e)).Space →ₗ[ℂ] Module.Dual ℂ (Z.upper e).measuredTests :=
  HaarLine.pairing (D := ↥((Z.upper e).stableOver (F.U (Z.top e)))) (V := (Z.upper e).SI)
    (Z.upper e).dh ((Z.upper e).orbital.pairMap ((Z.upper e).stableOver (F.U (Z.top e))))

omit [Fintype Z.E] in
theorem individual_eval (e : Z.E) (d : (F.extendedDist (Z.top e)).Space) (x : KOrbital.I C) :
    F.sourceDist.eval (F.individual L H e d) x = (F.extendedDist (Z.top e)).eval d (L e x) := by
  rw [← F.transpose_component]
  exact DFunLike.congr_fun (F.sourceDist.eval_transpose (Q := F.extended (Z.top e))
    (F.extendedDist (Z.top e)) (L e).toLinearMap (F.localComponent L H e) (fun _ => rfl) d) x

omit [Fintype Z.E] in
theorem individual_pairing (e : Z.E) (d : (F.extendedDist (Z.top e)).Space)
    (x : KOrbital.I C ⊗[ℂ] KOrbital.Mes C) :
    F.sourcePair (F.individual L H e d) x = F.stablePair e d (Z.measuredTests L x e) := by
  change F.sourceDist.eval (F.individual L H e d) (KOrbital.testCoord C (KOrbital.I C) x) =
    (F.extendedDist (Z.top e)).eval d ((Z.upper e).measuredCoord (Z.measuredTests L x e))
  rw [F.individual_eval, Z.measuredTests_apply]
  rfl

theorem transferGeom_pairing (d : ∀ e, (F.extendedDist (Z.top e)).Space)
    (x : KOrbital.I C ⊗[ℂ] KOrbital.Mes C) :
    F.sourcePair (F.transferGeom L H d) x = ∑ e, F.stablePair e (d e) (Z.measuredTests L x e) := by
  rw [F.transferGeom_sum, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun e _ => F.individual_pairing L H e (d e) x

end KDiagram.Fibers
end Langlands.Endoscopy.GeometricTransfer
