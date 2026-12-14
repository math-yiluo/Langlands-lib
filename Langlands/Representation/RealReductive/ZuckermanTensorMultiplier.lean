import Langlands.Representation.RealReductive.ZuckermanCoefficientActions
import Langlands.Representation.RealReductive.HarishChandraFiniteDual
import Langlands.Representation.Archimedean.GKModuleTransport

/-! # Multipliers between spaces of representative functions -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean HarishChandraPair
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w' w''

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "K" => R.maximalCompact
local notation "L" => R.complexLieAlgebra
local notation "𝔨" => R.kAlgebra
variable {R} {V : Type w} [AddCommGroup V] [Module ℂ V]
variable {W : Type w'} [AddCommGroup W] [Module ℂ W]

section Small

variable (E : ModuleRep.{v, u, u} R.compactPair) [FiniteDimensional ℂ E.Space]
  (T : E.Space →ₗ[ℂ] V →ₗ[ℂ] W)

private abbrev smallTensor (F : ModuleRep.{v, u, u} R.compactPair) :=
  E.tensorProduct F fun _ _ h => h.1

private def smallContract (F : ModuleRep.{v, u, u} R.compactPair) (p : F.Space →ₗ[ℂ] V) :
    E.Space ⊗[ℂ] F.Space →ₗ[ℂ] W :=
  TensorProduct.lift (((LinearMap.llcomp ℂ F.Space V W).flip p).comp T)

/-- Multiplication by a coefficient with values in linear maps. -/
private def smallMultiplier : E.Space →ₗ[ℂ] functions R V →ₗ[ℂ] functions R W where
  toFun x := {
    toFun f := ⟨fun k => T (E.groupAction k x) (f.val k), by
      obtain ⟨F, _, p, y, rfl⟩ := exists_coeff f
      exact ⟨smallTensor E F, inferInstance, smallContract E T F p, x ⊗ₜ y, fun _ => rfl⟩⟩
    map_add' f g := functions_ext fun k => map_add _ _ _
    map_smul' c f := functions_ext fun k => map_smul _ _ _ }
  map_add' x y := LinearMap.ext fun f => functions_ext fun k => by simp
  map_smul' c x := LinearMap.ext fun f => functions_ext fun k => by simp

@[simp] private theorem smallMultiplier_apply (x : E.Space) (f : functions R V) (k : K) :
    (smallMultiplier E T x f).val k = T (E.groupAction k x) (f.val k) := rfl

private theorem smallMultiplier_coeff (x : E.Space) (F : ModuleRep.{v, u, u} R.compactPair)
    [FiniteDimensional ℂ F.Space] (p : F.Space →ₗ[ℂ] V) (y : F.Space) :
    smallMultiplier E T x (coeff F p y) = coeff (smallTensor E F) (smallContract E T F p) (x ⊗ₜ y) := rfl

private theorem leftLie_smallMultiplier_apply (x : E.Space) (X : 𝔨) (f : functions R V) (k : K) :
    (leftLie R W X (smallMultiplier E T x f)).val k =
      T (E.groupAction k x) ((leftLie R V X f).val k) -
      T (E.lieAction X (E.groupAction k x)) (f.val k) := by
  obtain ⟨F, _, p, y, rfl⟩ := exists_coeff f
  rw [smallMultiplier_coeff, leftLie_coeff, leftLie_coeff]
  simp only [coeff_apply, LinearMap.comp_apply]
  change smallContract E T F p (tensorLieAction E.lieAction F.lieAction (-X)
    (E.groupAction k x ⊗ₜ F.groupAction k y)) = _
  rw [tensorLieAction_tmul, map_add, add_comm, sub_eq_add_neg]
  congr 1
  rw [map_neg, LinearMap.neg_apply, TensorProduct.neg_tmul, map_neg]
  rfl

end Small

variable (E : GKModule.{u,v,w''} R) [FiniteDimensional ℂ E.Space]

private abbrev smallIndex := ULift.{u} (Fin (Module.finrank ℂ E.Space))

private def smallEquiv : E.Space ≃ₗ[ℂ] (smallIndex E → ℂ) :=
  ((Module.finBasis ℂ E.Space).reindex Equiv.ulift.symm).equivFun

private abbrev smallCompact : ModuleRep.{v,u,u} R.compactPair where
  Space := smallIndex E → ℂ
  groupAction := Langlands.Clifford.transportRep (smallEquiv E) E.compactAction
  lieAction := transportLie (smallEquiv E) (E.lieAction.comp R.kAlgebra.incl)
  isGKModule := isGKModule_transport R.compactPair
    ⟨E.compatible.1, E.compatible.2.1, fun γ X h => E.compatible.2.2.1 γ X h,
      fun k X => E.compatible.2.2.2 k X⟩ (smallEquiv E)

variable (T : E.Space →ₗ[ℂ] V →ₗ[ℂ] W)

/-- Multiplication by a linear-map-valued coefficient of a finite module. -/
def tensorMultiplier : E.Space →ₗ[ℂ] functions R V →ₗ[ℂ] functions R W :=
  (smallMultiplier (smallCompact E) (T.comp (smallEquiv E).symm.toLinearMap)).comp
    (smallEquiv E).toLinearMap

@[simp] theorem tensorMultiplier_apply (x : E.Space) (f : functions R V) (k : K) :
    (tensorMultiplier E T x f).val k = T (E.compactAction k x) (f.val k) := by
  change T ((smallEquiv E).symm ((smallEquiv E) (E.compactAction k
    ((smallEquiv E).symm (smallEquiv E x))))) (f.val k) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

theorem leftLie_tensorMultiplier_apply (x : E.Space) (X : 𝔨) (f : functions R V) (k : K) :
    (leftLie R W X (tensorMultiplier E T x f)).val k =
      T (E.compactAction k x) ((leftLie R V X f).val k) -
      T (E.lieAction X (E.compactAction k x)) (f.val k) := by
  unfold tensorMultiplier
  rw [LinearMap.comp_apply, leftLie_smallMultiplier_apply]
  simp only [smallCompact, LinearMap.comp_apply, LinearEquiv.coe_coe, transportRep_apply,
    transportLie_apply, LinearEquiv.symm_apply_apply, LieHom.comp_apply]
  rfl

variable (V)

/-- The factor on the right is translated by the argument of the function. -/
def tensorInsert : E.Space →ₗ[ℂ] functions R V →ₗ[ℂ] functions R (V ⊗[ℂ] E.Space) :=
  tensorMultiplier E (TensorProduct.mk ℂ V E.Space).flip

@[simp] theorem tensorInsert_apply (x : E.Space) (f : functions R V) (k : K) :
    (tensorInsert V E x f).val k = f.val k ⊗ₜ[ℂ] E.compactAction k x :=
  tensorMultiplier_apply E (TensorProduct.mk ℂ V E.Space).flip x f k

/-- Contraction of the second factor against a linear functional. -/
def evalTensorRight : Module.Dual ℂ E.Space →ₗ[ℂ] V ⊗[ℂ] E.Space →ₗ[ℂ] V where
  toFun φ := TensorProduct.lift (((LinearMap.lsmul ℂ V).comp φ).flip)
  map_add' φ ψ := by
    apply TensorProduct.ext'
    intro v f
    exact add_smul (φ f) (ψ f) v
  map_smul' c φ := by
    apply TensorProduct.ext'
    intro v f
    exact mul_smul c (φ f) v

omit [FiniteDimensional ℂ E.Space] in
@[simp] theorem evalTensorRight_tmul (φ : Module.Dual ℂ E.Space) (v : V) (x : E.Space) :
    evalTensorRight V E φ (v ⊗ₜ[ℂ] x) = φ x • v := rfl

local instance : FiniteDimensional ℂ E.finiteDual.Space :=
  inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ E.Space))

/-- The right factor is contracted against a translated dual vector. -/
def tensorExtract : Module.Dual ℂ E.Space →ₗ[ℂ] functions R (V ⊗[ℂ] E.Space) →ₗ[ℂ] functions R V :=
  tensorMultiplier E.finiteDual (evalTensorRight V E)

@[simp] theorem tensorExtract_apply (φ : Module.Dual ℂ E.Space)
    (g : functions R (V ⊗[ℂ] E.Space)) (k : K) :
    (tensorExtract V E φ g).val k = evalTensorRight V E (φ.comp (E.compactAction k⁻¹)) (g.val k) :=
  tensorMultiplier_apply E.finiteDual (evalTensorRight V E) φ g k

theorem tensorExtract_insert (φ : Module.Dual ℂ E.Space) (x : E.Space) (f : functions R V) :
    tensorExtract V E φ (tensorInsert V E x f) = φ x • f := by
  apply functions_ext
  intro k
  rw [tensorExtract_apply, tensorInsert_apply, evalTensorRight_tmul, LinearMap.comp_apply,
    ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
  rfl

theorem sum_tensorInsert_extract {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ E.Space)
    (g : functions R (V ⊗[ℂ] E.Space)) :
    ∑ i, tensorInsert V E (b i) (tensorExtract V E (b.coord i) g) = g := by
  apply functions_ext
  intro k
  simp only [Submodule.coe_sum, Finset.sum_apply, tensorInsert_apply, tensorExtract_apply]
  generalize g.val k = a
  induction a using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hy, hz]
  | tmul v f =>
    simp only [evalTensorRight_tmul, LinearMap.comp_apply, Module.Basis.coord_apply,
      TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, ← map_smul, ← map_sum,
      b.sum_repr, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

end Langlands.RealReductive.Zuckerman
