import Langlands.Endoscopy.TwistedTransferFactor.Discriminant
import Langlands.Endoscopy.Weighted.ToralDeterminant
import Langlands.GroupScheme.Lie.SurjectiveDifferentialLifting
import Langlands.GroupScheme.Lie.LinearBaseChangeNaturality
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.Endoscopy.SimultaneousTransfer.TransitionClass
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance

/-! # Descent of the moving determinant from the algebraic closure -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer
open Weighted (detModuloKernel detModuloKernel_baseChange)

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem det_intertwine {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (a : Module.End k V) (b : Module.End k W)
    (e : V ≃ₗ[k] W) (h : ∀ v, e (a v) = b (e v)) :
    detModuloKernel (LinearMap.id - a) = detModuloKernel (LinearMap.id - b) := by
  rw [← Weighted.LeviDiscriminant.detModuloKernel_conj (LinearMap.id - a) e]
  congr 1
  refine LinearMap.ext fun w => ?_
  obtain ⟨v, rfl⟩ := e.surjective w
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    LinearMap.sub_apply, LinearMap.id_apply, map_sub, h]

variable {F : Type u} [Field F] {G H J : GroupScheme (Spec (CommRingCat.of F))}

section ScalarExtension

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
variable (K : Type u) [Field K] [Algebra F K]
local notation "bc" => GroupScheme.baseChange (algebraBaseMap F K)

local instance geometric_affine : IsAffineHom ((bc).obj G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

local instance geometric_comm : CommGroup (lieKernel ((bc).obj G) K) :=
  lieKernelCommGroup _

private theorem movingDet_extend (α : G ≅ G) (p : rationalPoints G) :
    algebraMap F K (movingDet (adjointDifferential α p)) =
      detModuloKernel (LinearMap.id - adjointDifferential ((bc).mapIso α)
        (baseChangeBasePoint (algebraBaseMap F K) G p)) := by
  let a := (adjointAt α p).hom
  have ha : (bc).map a =
      (adjointAt ((bc).mapIso α) (baseChangeBasePoint (algebraBaseMap F K) G p)).hom := by
    rw [show a = (adjointAt α p).hom from rfl, adjointAt, Iso.trans_hom,
      Functor.map_comp, baseChange_innerIso_hom]
    rfl
  unfold adjointDifferential
  rw [← ha]
  change algebraMap F K (detModuloKernel (LinearMap.id - Lie.targetMapLinear a F)) = _
  rw [← detModuloKernel_baseChange, LinearMap.baseChange_sub, LinearMap.baseChange_id]
  let e := Lie.kernelBaseChangeLinearEquiv F K G K
  refine det_intertwine _ _ ((Lie.kernelScalarExtension G K).trans e.symm) fun v => ?_
  apply e.injective
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    ← Lie.targetMapLinear_kernelScalarExtension a K]
  dsimp only [e]
  rw [Lie.kernelBaseChangeLinearEquiv_target F K K a, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]

end ScalarExtension

private theorem det_conj [IsAffineHom G.X.hom] (α : G ≅ G) (x p : rationalPoints G) :
    detModuloKernel (LinearMap.id - adjointDifferential α p) =
    detModuloKernel (LinearMap.id - adjointDifferential α ((rationalTwist α).conj x p)) := by
  symm
  refine det_intertwine _ _ (Lie.targetEquiv (G.innerIso x) F) fun v => ?_
  apply Additive.toMul.injective
  apply Subtype.ext
  simp only [Lie.targetEquiv_apply, adjointDifferential, lieKernelTargetLinear_val,
    Category.assoc, ← Grp.comp_hom_hom, adjointAt_conj]

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

theorem movingDet_geometric (α : G ≅ G) (p q : rationalPoints G)
    (h : geometricConjugate α p q) :
    movingDet (adjointDifferential α p) = movingDet (adjointDifferential α q) := by
  apply (algebraMap F (AlgebraicClosure F)).injective
  rw [movingDet_extend (AlgebraicClosure F), movingDet_extend (AlgebraicClosure F)]
  obtain ⟨x, hx⟩ := h
  rw [← hx]
  exact det_conj _ _ _

open Langlands.GroupScheme.GaloisPointComparison

variable {θ : H ≅ H} {φ : J ≅ J}

theorem geometric_project (E : Auxiliary θ φ) (p q : rationalPoints J)
    (h : geometricConjugate φ p q) : geometricConjugate θ (E.project p) (E.project q) := by
  obtain ⟨x, hx⟩ := (StableRepresentatives.geometricConjugate_iff φ p q).mp h
  apply (StableRepresentatives.geometricConjugate_iff θ _ _).mpr
  refine ⟨_, (E.projBar_conj x p).symm.trans ?_⟩
  rw [hx, ← GaloisPointComparison.rationalExtend_map F (AlgebraicClosure F) E.π q]

theorem project_translate (E : Auxiliary θ φ) (c : rationalPoints E.C.toGrp)
    (p : rationalPoints J) : E.project (E.includeCenter c * p) = E.project p := by
  have hc : E.includeCenter c ∈ E.project.ker := E.project_ker.symm ▸ ⟨c, rfl⟩
  rw [map_mul, MonoidHom.mem_ker.mp hc, one_mul]

theorem discriminantInvariance : DiscriminantStatement.{u} := by
  refine ⟨fun _ _ _ _ _ => movingDet_geometric, ?_⟩
  intro F _ _ _ _ G H J _ _ _ _ α θ φ E δ ε c p q hδ hp
  have hd := geometric_project E _ _ hδ
  rw [project_translate] at hd
  unfold Transfer.deltaIV sqrtDiscriminant sqrtMovingDet
  rw [movingDet_geometric α _ _ hp, movingDet_geometric θ _ _ hd]

end Langlands.Endoscopy.TwistedTransferFactor
