import Langlands.Representation.RealReductive.ZuckermanRepresentativeFunctions

/-! # Commuting actions on representative functions -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean HarishChandraPair
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "K" => R.maximalCompact
local notation "L" => R.complexLieAlgebra
local notation "𝔨" => R.kAlgebra
variable {R} {V : Type w} [AddCommGroup V] [Module ℂ V]

@[ext] theorem functions_ext {f g : functions R V} (h : ∀ k, f.val k = g.val k) : f = g :=
  Subtype.ext (funext h)

/-- Apply an endomorphism to the values of a representative function. -/
def pointwise (R : RealReductiveGroup A G) :
    Module.End ℂ V →ₗ[ℂ] Module.End ℂ (functions R V) where
  toFun T := {
    toFun f := ⟨fun k => T (f.val k), by
      obtain ⟨E, _, p, x, rfl⟩ := exists_coeff f
      exact ⟨E, inferInstance, T.comp p, x, fun _ => rfl⟩⟩
    map_add' f g := functions_ext fun k => map_add T _ _
    map_smul' c f := functions_ext fun k => map_smul T _ _ }
  map_add' T U := LinearMap.ext fun f => functions_ext fun k => rfl
  map_smul' c T := LinearMap.ext fun f => functions_ext fun k => rfl

@[simp] theorem pointwise_apply (T : Module.End ℂ V) (f : functions R V) (k : K) :
    (pointwise R T f).val k = T (f.val k) := rfl

theorem pointwise_coeff (T : Module.End ℂ V) (E : ModuleRep.{v, u, u} R.compactPair)
    [FiniteDimensional ℂ E.Space] (p : E.Space →ₗ[ℂ] V) (x : E.Space) :
    pointwise R T (coeff E p x) = coeff E (T.comp p) x := rfl

theorem leftLie_pointwise (T : Module.End ℂ V) (X : 𝔨) (f : functions R V) :
    leftLie R V X (pointwise R T f) = pointwise R T (leftLie R V X f) := by
  obtain ⟨E, _, p, x, rfl⟩ := exists_coeff f
  rw [pointwise_coeff, leftLie_coeff, leftLie_coeff]
  rfl

section Multiplier

variable (E : ModuleRep.{v, u, u} R.compactPair) [FiniteDimensional ℂ E.Space]
  (T : E.Space →ₗ[ℂ] Module.End ℂ V)

private abbrev tensor (F : ModuleRep.{v, u, u} R.compactPair) :=
  E.tensorProduct F fun _ _ h => h.1

private def contract (F : ModuleRep.{v, u, u} R.compactPair) (p : F.Space →ₗ[ℂ] V) :
    E.Space ⊗[ℂ] F.Space →ₗ[ℂ] V :=
  TensorProduct.lift (((LinearMap.llcomp ℂ F.Space V V).flip p).comp T)

/-- Multiplication by a coefficient with values in endomorphisms. -/
def multiplier : E.Space →ₗ[ℂ] Module.End ℂ (functions R V) where
  toFun x := {
    toFun f := ⟨fun k => T (E.groupAction k x) (f.val k), by
      obtain ⟨F, _, p, y, rfl⟩ := exists_coeff f
      exact ⟨tensor E F, inferInstance, contract E T F p, x ⊗ₜ y, fun _ => rfl⟩⟩
    map_add' f g := functions_ext fun k => map_add _ _ _
    map_smul' c f := functions_ext fun k => map_smul _ _ _ }
  map_add' x y := LinearMap.ext fun f => functions_ext fun k => by simp
  map_smul' c x := LinearMap.ext fun f => functions_ext fun k => by simp

@[simp] theorem multiplier_apply (x : E.Space) (f : functions R V) (k : K) :
    (multiplier E T x f).val k = T (E.groupAction k x) (f.val k) := rfl

private theorem multiplier_coeff (x : E.Space) (F : ModuleRep.{v, u, u} R.compactPair)
    [FiniteDimensional ℂ F.Space] (p : F.Space →ₗ[ℂ] V) (y : F.Space) :
    multiplier E T x (coeff F p y) = coeff (tensor E F) (contract E T F p) (x ⊗ₜ y) := rfl

theorem leftLie_multiplier_apply (x : E.Space) (X : 𝔨) (f : functions R V) (k : K) :
    (leftLie R V X (multiplier E T x f)).val k =
      T (E.groupAction k x) ((leftLie R V X f).val k) -
      T (E.lieAction X (E.groupAction k x)) (f.val k) := by
  obtain ⟨F, _, p, y, rfl⟩ := exists_coeff f
  rw [multiplier_coeff, leftLie_coeff, leftLie_coeff]
  simp only [coeff_apply, LinearMap.comp_apply]
  change contract E T F p (tensorLieAction E.lieAction F.lieAction (-X)
    (E.groupAction k x ⊗ₜ F.groupAction k y)) = _
  rw [tensorLieAction_tmul, map_add, add_comm, sub_eq_add_neg]
  congr 1
  rw [map_neg, LinearMap.neg_apply, TensorProduct.neg_tmul, map_neg]
  rfl

theorem rightAction_multiplier (x : E.Space) (g : K) (f : functions R V) :
    rightAction R V g (multiplier E T x f) =
      multiplier E T (E.groupAction g x) (rightAction R V g f) := by
  exact functions_ext fun k => by simp

end Multiplier

variable (ρ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- The diagonal compact Lie action used to form relative cochains. -/
def diagonal : 𝔨 →ₗ⁅ℂ⁆ Module.End ℂ (functions R V) where
  toLinearMap := (leftLie R V).toLinearMap +
    (pointwise R).comp (ρ.comp R.kAlgebra.incl).toLinearMap
  map_lie' := by
    intro X Y
    apply LinearMap.ext
    intro f
    simp [LieRing.of_associative_ring_bracket, leftLie_pointwise]
    apply functions_ext
    intro k
    simp
    abel

@[simp] theorem diagonal_apply (X : 𝔨) (f : functions R V) (k : K) :
    (diagonal ρ X f).val k = (leftLie R V X f).val k + ρ X (f.val k) := rfl

/-- The action of the full complex Lie algebra, twisted by the adjoint action. -/
def twisted : L →ₗ⁅ℂ⁆ Module.End ℂ (functions R V) where
  toLinearMap := multiplier (adjointModule R) ρ.toLinearMap
  map_lie' := by
    intro X Y
    apply LinearMap.ext
    intro f
    apply functions_ext
    intro k
    change ρ (R.pairAdjoint k ⁅X, Y⁆) (f.val k) =
      ρ (R.pairAdjoint k X) (ρ (R.pairAdjoint k Y) (f.val k)) -
      ρ (R.pairAdjoint k Y) (ρ (R.pairAdjoint k X) (f.val k))
    rw [R.pairAdjoint_lie, LieHom.map_lie]
    rfl

@[simp] theorem twisted_apply (X : L) (f : functions R V) (k : K) :
    (twisted ρ X f).val k = ρ (R.pairAdjoint k X) (f.val k) := rfl

theorem rightAction_twisted (g : K) (X : L) (f : functions R V) :
    rightAction R V g (twisted ρ X f) = twisted ρ (R.pairAdjoint g X) (rightAction R V g f) :=
  rightAction_multiplier (adjointModule R) ρ.toLinearMap X g f

theorem diagonal_rightAction (X : 𝔨) (g : K) (f : functions R V) :
    diagonal ρ X (rightAction R V g f) = rightAction R V g (diagonal ρ X f) := by
  exact functions_ext fun k => by simp [leftLie_rightAction]

theorem diagonal_rightLie (X Y : 𝔨) (f : functions R V) :
    diagonal ρ X (rightLie R V Y f) = rightLie R V Y (diagonal ρ X f) := by
  change leftLie R V X (rightLie R V Y f) + pointwise R (ρ X) (rightLie R V Y f) =
    rightLie R V Y (leftLie R V X f + pointwise R (ρ X) f)
  rw [map_add, leftLie_rightLie]
  obtain ⟨E, _, p, x, rfl⟩ := exists_coeff f
  rw [pointwise_coeff, rightLie_coeff, rightLie_coeff, pointwise_coeff]

theorem diagonal_twisted (Y : 𝔨) (X : L) (f : functions R V) :
    diagonal ρ Y (twisted ρ X f) = twisted ρ X (diagonal ρ Y f) := by
  apply functions_ext
  intro k
  have h : (leftLie R V Y (twisted ρ X f)).val k =
      ρ (R.pairAdjoint k X) ((leftLie R V Y f).val k) -
      ρ ⁅(Y : L), R.pairAdjoint k X⁆ (f.val k) :=
    leftLie_multiplier_apply (adjointModule R) ρ.toLinearMap X Y f k
  rw [diagonal_apply, h, twisted_apply, twisted_apply, diagonal_apply]
  simp [LieRing.of_associative_ring_bracket]
  abel

/-- Pointwise comparison of the two compact derivatives before passing to cohomology. -/
theorem twisted_sub_rightLie_apply (X : 𝔨) (f : functions R V) (k : K) :
    (twisted ρ X f - rightLie R V X f).val k =
      (diagonal ρ (R.compactPair.ad k X) f).val k := by
  simp only [Submodule.coe_sub, Pi.sub_apply, twisted_apply, diagonal_apply, leftLie_ad_apply]
  rw [sub_eq_add_neg, add_comm]
  rfl

end Langlands.RealReductive.Zuckerman
