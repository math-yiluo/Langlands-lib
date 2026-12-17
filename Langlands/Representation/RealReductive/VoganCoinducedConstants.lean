import Langlands.Representation.RealReductive.VoganCoinducedAdjunction

/-! # Constant coefficients in the opposite coordinates of coinduction -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganThetaParabolic.Coinduced
open Langlands.Archimedean.HarishChandraPair Langlands.FiniteVectors
open Langlands.Algebra Langlands.Algebra.UniversalEnveloping UniversalEnvelopingAlgebra
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R) (W : ModuleRep.{v,u,w} Q.parabolicPair)
local notation "N" => Q.oppositeNilradical
local notation "B" => Q.levi.group.maximalCompact
local notation "U" => UniversalEnvelopingAlgebra ℂ (N)
local notation "j" => LieEnvelopingEquiv.map Q.oppositeNilradical.incl

/-- Augmentation in opposite coordinates. -/
def augmentation : (U) →ₐ[ℂ] ℂ := lift ℂ (0 : (N) →ₗ⁅ℂ⁆ ℂ)

theorem augmentation_generator (X : (N)) : augmentation Q (ι ℂ X) = 0 := by
  rw [augmentation,lift_ι_apply]; rfl

theorem augmentation_adjoint (k : B) (a : U) :
    augmentation Q (LieEnvelopingEquiv.map (Q.oppositeAdjoint k) a) = augmentation Q a := by
  have h : (augmentation Q).comp (LieEnvelopingEquiv.map (Q.oppositeAdjoint k)) =
      augmentation Q := by
    apply envelopingAlgHom_ext
    intro X
    rw [AlgHom.comp_apply,LieEnvelopingEquiv.map_generator,augmentation_generator,
      augmentation_generator]
  exact DFunLike.congr_fun h a

private def algebraicConstant : W.Space →ₗ[ℂ] algebraic Q W :=
  (complementRestriction Q.isCompl_oppositeNilradical (lift ℂ W.lieAction)).symm.toLinearMap.comp
    ({ toFun := fun x => (augmentation Q).toLinearMap.smulRight x
       map_add' := fun x y => by ext a; exact smul_add _ x y
       map_smul' := fun c x => by ext a; exact smul_comm (augmentation Q a) c x } :
      W.Space →ₗ[ℂ] (U) →ₗ[ℂ] W.Space)

private theorem algebraicConstant_apply (x : W.Space) (a : U) :
    (algebraicConstant Q W x).val (j a) = augmentation Q a • x := by
  unfold algebraicConstant
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,complementRestriction_symm_apply]
  rfl

private theorem algebraicConstant_group (k : B) (x : W.Space) :
    (algebraicConstant Q W (W.groupAction k x)).val =
      ambientAction Q W k (algebraicConstant Q W x).val := by
  let g : algebraic Q W := ⟨_, action_mem Q W k (algebraicConstant Q W x).property⟩
  suffices h : algebraicConstant Q W (W.groupAction k x) = g from congrArg Subtype.val h
  apply (complementRestriction Q.isCompl_oppositeNilradical (lift ℂ W.lieAction)).injective
  ext a
  rw [complementRestriction_apply,complementRestriction_apply,algebraicConstant_apply]
  change _ = W.groupAction k ((algebraicConstant Q W x).val (adjoint Q k⁻¹ (j a)))
  rw [adjoint_apply,Q.envelopingAdjoint_opposite,algebraicConstant_apply,
    augmentation_adjoint,map_smul]

/-- The compact Levi equivariant section of evaluation at one, supported
in polynomial degree zero on the opposite enveloping algebra. -/
def constants : W.Space →ₗ[ℂ] space Q W :=
  let f := (algebraic Q W).subtype.comp (algebraicConstant Q W)
  let t := f.intertwiningMap_of_isIntertwiningMap W.groupAction (ambientAction Q W)
    (algebraicConstant_group Q W)
  f.codRestrict _ fun x => ⟨(algebraicConstant Q W x).property,(W.isGKModule.1 x).map t⟩

theorem constants_group (k : B) (x : W.Space) :
    constants Q W (W.groupAction k x) = groupAction Q W k (constants Q W x) :=
  Subtype.ext (algebraicConstant_group Q W k x)

theorem constants_apply (x : W.Space) (a : U) :
    (constants Q W x).val (j a) = augmentation Q a • x := algebraicConstant_apply Q W x a

theorem counit_constants (x : W.Space) : counit Q W (constants Q W x) = x := by
  have h := constants_apply Q W x 1
  rw [map_one (j),map_one (augmentation Q),one_smul] at h
  exact h

theorem ext_opposite {f g : space Q W} (h : ∀ a : U, f.val (j a) = g.val (j a)) : f = g := by
  let e := complementRestriction Q.isCompl_oppositeNilradical (lift ℂ W.lieAction)
  have he : (⟨f.val,f.property.1⟩ : algebraic Q W) = ⟨g.val,g.property.1⟩ :=
    e.injective (LinearMap.ext h)
  exact Subtype.ext (congrArg (fun y : algebraic Q W => y.val) he)

theorem lie_opposite_constants (X : (N)) (x : W.Space) :
    lieAction Q W X.val (constants Q W x) = 0 := by
  apply ext_opposite
  intro a
  change (constants Q W x).val (j a * ι ℂ ((N).incl X)) = 0
  rw [← LieEnvelopingEquiv.map_generator,← map_mul,constants_apply,map_mul,
    augmentation_generator,mul_zero,zero_smul]

end Langlands.RealReductive.VoganThetaParabolic.Coinduced
