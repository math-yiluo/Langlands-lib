import Langlands.Representation.RealReductive.VoganTransferPeriods
import Langlands.Representation.RealReductive.GeneralizedCentralCharacterDecomposition

/-! # Highest vectors on the compact Levi -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open RealReductiveGroup
open scoped TensorProduct
open private exists_simultaneous_eigenvector from
  Langlands.Representation.RealReductive.GeneralizedCentralCharacterDecomposition
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w

private theorem exists_joint_max {T E : Type*} [AddCommGroup T] [Module ℝ T]
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
    (d : T →ₗ[ℝ] Module.End ℂ E) (hc : ∀ X Y, Commute (d X) (d Y)) (U : T) :
    ∃ (lam : T →ₗ[ℝ] ℂ) (x : E), x ≠ 0 ∧ (∀ Y, d Y x = lam Y • x) ∧
      ∀ (τ : T →ₗ[ℝ] ℂ) (y : E), y ≠ 0 → (∀ Y, d Y y = τ Y • y) → (τ U).im ≤ (lam U).im := by
  let S := {c : ℂ | ∃ (lam : T →ₗ[ℝ] ℂ) (x : E), x ≠ 0 ∧ (∀ Y, d Y x = lam Y • x) ∧ lam U = c}
  have hf : S.Finite := by
    apply (d U).finite_hasEigenvalue.subset
    rintro _ ⟨lam,x,hx,he,rfl⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr (he U),hx⟩
  have hn : S.Nonempty := by
    obtain ⟨x,hx,hw⟩ := exists_simultaneous_eigenvector d hc
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hx
    let lam := ((l.comp (LinearMap.applyₗ x)).restrictScalars ℝ).comp d
    refine ⟨lam U,lam,x,hx,fun Y => ?_,rfl⟩
    obtain ⟨c,he⟩ := hw Y
    change d Y x = l (d Y x) • x
    rw [he,map_smul,hl,smul_eq_mul,mul_one]
  obtain ⟨_,⟨lam,x,hx,he,rfl⟩,hm⟩ := Set.exists_max_image S Complex.im hf hn
  exact ⟨lam,x,hx,he,fun τ y hy h => hm _ ⟨τ,y,hy,h,rfl⟩⟩

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
local notation "C" => R.compactModel
namespace VoganThetaParabolic
variable (Q : VoganThetaParabolic R)

/-- Inclusion of the complex compact Levi algebra in the complex Lie algebra of the model. -/
def modelInclusion : Q.levi.group.kAlgebra →ₗ⁅ℂ⁆ (C).complexLieAlgebra :=
  R.compactModelComplex.symm.toLieHom.comp Q.compactLieInclusion

theorem modelInclusion_injective : Function.Injective Q.modelInclusion :=
  R.compactModelComplex.symm.injective.comp Q.compactLieInclusion_injective

end VoganThetaParabolic

namespace VoganCharacterData.BottomCartan
variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R} (B : γ.BottomCartan)
  (h : Q.HasRootGeometry γ.cartan γ.weight) (μ : VoganCompactType.{u,v,w} Q.levi.group)
local notation "L" => Q.levi.group
local notation "j" => Q.modelInclusion
local notation "a" => Q.transferLie μ

def liftOne : B.T →ₗ[ℝ] (L).kAlgebra where
  toFun Y := (L).compactTmul 1 (B.lift h Y)
  map_add' X Y := by
    rw [map_add]
    apply Subtype.ext
    exact TensorProduct.tmul_add _ _ _
  map_smul' c X := by
    rw [map_smul]
    apply Subtype.ext
    exact TensorProduct.tmul_smul _ _ _

theorem model_liftOne (Y : B.T) : (j) (B.liftOne h Y) = (1 : ℂ) ⊗ₜ[ℝ] Y.val := by
  change R.compactModelComplex.symm (Q.compactLieInclusion ((L).compactTmul 1 (B.lift h Y))) = _
  rw [B.lift_tmul,← compactModelComplex_tmul,LieEquiv.symm_apply_apply]

theorem lie_liftOne (X Y : B.T) : ⁅B.liftOne h X,B.liftOne h Y⁆ = 0 := by
  apply Q.modelInclusion_injective
  rw [LieHom.map_lie,B.model_liftOne,B.model_liftOne,LieAlgebra.ExtendScalars.bracket_tmul,
    lie_eq_zero_of_isCartanSubalgebra B.ht.1 X.property Y.property,TensorProduct.tmul_zero,map_zero]

theorem root_bracket {α : B.T →ₗ[ℝ] ℂ} (E : (L).kAlgebra)
    (he : (j) E ∈ (C).rootSpace B.T α) (Y : B.T) : ⁅B.liftOne h Y,E⁆ = α Y • E := by
  apply Q.modelInclusion_injective
  rw [LieHom.map_lie,B.model_liftOne,map_smul]
  exact ((C).mem_rootSpace B.T).mp he Y

/-- A joint weight vector of the twisted Levi representation killed by the positive root
spaces of the Levi, with positivity measured on the compact model. -/
def IsTransferHighest (lam : B.T →ₗ[ℝ] ℂ) (x : μ.module.Space) : Prop :=
  x ≠ 0 ∧ (∀ Y, (a) (B.liftOne h Y) x = lam Y • x) ∧
    ∀ α ∈ B.positives, ∀ E, (j) E ∈ (C).rootSpace B.T α → (a) E x = 0

set_option maxHeartbeats 800000 in
theorem exists_transferHighest : ∃ lam x, B.IsTransferHighest h μ lam x := by
  let := μ.finite
  let := μ.irreducible.1
  let d := ((a).toLinearMap.restrictScalars ℝ).comp (B.liftOne h)
  have hc (X Y : B.T) : Commute (d X) (d Y) := by
    apply sub_eq_zero.mp
    change ⁅(a) (B.liftOne h X),(a) (B.liftOne h Y)⁆ = 0
    rw [← LieHom.map_lie,B.lie_liftOne,map_zero]
  obtain ⟨lam,x,hx,he,hm⟩ := exists_joint_max d hc B.U
  refine ⟨lam,x,hx,he,fun α hα E hE => ?_⟩
  by_contra hn
  have hp : 0 < (α B.U).im := hα.2
  have hl := hm (lam + α) ((a) E x) hn (fun Y => by
    have hh := DFunLike.congr_fun ((a).map_lie (B.liftOne h Y) E) x
    rw [B.root_bracket h E hE,map_smul,LinearMap.smul_apply,Ring.lie_def,LinearMap.sub_apply,
      Module.End.mul_apply,Module.End.mul_apply] at hh
    have hy : (a) (B.liftOne h Y) x = lam Y • x := he Y
    rw [hy,map_smul] at hh
    rw [LinearMap.add_apply,add_smul,add_comm]
    exact sub_eq_iff_eq_add.mp hh.symm)
  rw [LinearMap.add_apply,Complex.add_im] at hl
  linarith

end VoganCharacterData.BottomCartan
end Langlands.RealReductive
