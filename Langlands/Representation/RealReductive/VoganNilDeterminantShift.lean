import Langlands.Representation.RealReductive.VoganLeviCenterAction
import Langlands.Representation.RealReductive.VoganCoinductionDeterminant
import Langlands.Algebra.HarishChandra.LeviComponentFacts
import Langlands.Algebra.HarishChandra.ScalarShiftComplexification

/-! # Removing the nilradical determinant from a Levi character -/
noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganThetaParabolic
open Langlands.Archimedean.HarishChandraPair ModuleRep
open Langlands.Algebra.HarishChandra UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R)
local notation "L" => Q.levi.group.complexLieAlgebra
local notation "Z" => Q.levi.group.envelopingCenter
local notation "D" => Q.onLevi Q.nilModule
local instance : FiniteDimensional ℂ (D).Space := by
  change FiniteDimensional ℂ Q.nilradical
  infer_instance

private theorem lift_shift {M V : Type*} [LieRing M] [LieAlgebra ℂ M]
    [AddCommGroup V] [Module ℂ V] (π ρ : M →ₗ⁅ℂ⁆ Module.End ℂ V)
    (d : Module.Dual ℂ M) (hd : ∀ X Y, d ⁅X,Y⁆ = 0)
    (h : ∀ X v, ρ X v = π X v + d X • v) (a : UniversalEnvelopingAlgebra ℂ M) :
    lift ℂ ρ a = lift ℂ π (scalarShift d hd a) := by
  have he : lift ℂ ρ = (lift ℂ π).comp (scalarShift d hd) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change lift ℂ ρ (ι ℂ X) = lift ℂ π (scalarShift d hd (ι ℂ X))
    rw [lift_ι_apply,scalarShift_ι,map_add,lift_ι_apply,AlgHom.commutes]
    exact LinearMap.ext (h X)
  rw [he]
  rfl

private theorem trace_lie_zero (X Y : L) : (D).detDifferential ⁅X,Y⁆ = 0 := by
  change LinearMap.trace ℂ (D).Space ((D).lieAction ⁅X,Y⁆) = 0
  rw [LieHom.map_lie,LinearMap.trace_lie]

private theorem neg_trace_lie_zero (X Y : L) : (-(D).detDifferential) ⁅X,Y⁆ = 0 := by
  rw [LinearMap.neg_apply,Q.trace_lie_zero,neg_zero]

/-- Pullback of the scalar shift by the differential of the full nilradical determinant. -/
def inputCharacter (ψ : (Z) →ₐ[ℂ] ℂ) : (Z) →ₐ[ℂ] ℂ :=
  ψ.comp (((scalarShift (D).detDifferential Q.trace_lie_zero).comp (Z).val).codRestrict
    (Z) (fun a => scalarShift_mem_center _ Q.trace_lie_zero a.prop))

variable {Q}
  {W : ModuleRep.{v,u,w} Q.levi.group.harishChandraPair}

theorem standardInput_character {ψ : Q.levi.group.envelopingCenter →ₐ[ℂ] ℂ}
    (h : HasSpecifiedInfinitesimalCharacter Q.levi.group W.lieAction ψ) :
    HasSpecifiedInfinitesimalCharacter Q.levi.group
      ((Q.standardInput W).lieAction.comp Q.leviToLie) (Q.inputCharacter ψ) := by
  intro a
  refine (lift_shift W.lieAction ((Q.standardInput W).lieAction.comp Q.leviToLie)
    _ Q.trace_lie_zero ?_ a.val).trans ?_
  · intro X v
    change W.lieAction (Q.projection (Q.leviToLie X)) v + (D).detDifferential X • v = _
    rw [Q.projection_leviToLie]
  exact h ⟨_,scalarShift_mem_center _ Q.trace_lie_zero a.prop⟩

variable (Q) (T : ModuleRep.{v,u,w} Q.parabolicPair)

/-- Restriction to the Levi followed by the inverse determinant twist. -/
def untwistedLevi : ModuleRep.{v,u,w} Q.levi.group.harishChandraPair :=
  detUntwist (D) (fun _ _ h => h.1) (fun _ _ h => Q.levi.group.isPairTangent_inv h) (Q.onLevi T)

theorem untwistedLevi_lie (X : L) (x : T.Space) :
    (Q.untwistedLevi T).lieAction X x = T.lieAction (Q.leviToLie X) x - (D).detDifferential X • x :=
  detUntwist_lie _ _ _ _ _ _

theorem untwistedLevi_group (k : Q.levi.group.maximalCompact) (x : T.Space) :
    (Q.untwistedLevi T).groupAction k x =
      LinearMap.det (Q.nilModule.groupAction k⁻¹) • T.groupAction k x :=
  detUntwist_group _ _ _ _ _ _

theorem untwistedLevi_eigenvector {ψ : Q.levi.group.envelopingCenter →ₐ[ℂ] ℂ}
    (x : T.Space)
    (hx : ∀ a, Q.leviCenterAction T a x = Q.inputCharacter ψ a • x) (a : Z) :
    lift ℂ (Q.untwistedLevi T).lieAction a.val x = ψ a • x := by
  let f := scalarShift (-(D).detDifferential) Q.neg_trace_lie_zero
  have he := lift_shift (T.lieAction.comp Q.leviToLie) (Q.untwistedLevi T).lieAction _
    Q.neg_trace_lie_zero (fun X y => by
      rw [LinearMap.neg_apply,neg_smul,← sub_eq_add_neg]
      exact Q.untwistedLevi_lie T X y) a.val
  let b : Z := ⟨f a.val,scalarShift_mem_center _ Q.neg_trace_lie_zero a.prop⟩
  have hb : Q.inputCharacter ψ b = ψ a := by
    apply congrArg ψ
    exact Subtype.ext (scalarShift_scalarShift_eq_self _ _ Q.trace_lie_zero
      Q.neg_trace_lie_zero (add_neg_cancel _) a.val)
  rw [← hb]
  refine (LinearMap.congr_fun he x).trans ?_
  exact hx b

end Langlands.RealReductive.VoganThetaParabolic
