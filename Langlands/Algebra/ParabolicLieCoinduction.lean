import Langlands.Representation.Archimedean.SpecialUnitaryRegularCohomologyStatement
import Mathlib.Algebra.Lie.UniversalEnveloping

/-! # Algebraic coinduction from a Levi quotient -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Algebra

open UniversalEnvelopingAlgebra
open Langlands.Archimedean (IsIrreducibleLieRepresentation)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g l E V : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]

local notation "U" => UniversalEnvelopingAlgebra ℂ

/-- Linear maps on the enveloping algebra that transform by a Levi action on
the left and vanish on the left products by the positive Lie subalgebra. -/
def parabolicCoinduction (j : l →ₗ⁅ℂ⁆ g) (N : LieSubalgebra ℂ g)
    (σ : l →ₗ⁅ℂ⁆ Module.End ℂ E) : Submodule ℂ (U g →ₗ[ℂ] E) where
  carrier := {f | (∀ X : l, ∀ u : U g, f (ι ℂ (j X) * u) = σ X (f u)) ∧
    ∀ Y : N, ∀ u : U g, f (ι ℂ (Y : g) * u) = 0}
  zero_mem' := by simp
  add_mem' {f w} hf hw := by
    refine ⟨fun X u => ?_, fun Y u => ?_⟩
    · rw [LinearMap.add_apply, LinearMap.add_apply, map_add, hf.1 X u, hw.1 X u]
    · rw [LinearMap.add_apply, hf.2 Y u, hw.2 Y u, add_zero]
  smul_mem' c f hf := by
    refine ⟨fun X u => ?_, fun Y u => ?_⟩
    · rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hf.1 X u]
    · rw [LinearMap.smul_apply, hf.2 Y u, smul_zero]

variable (j : l →ₗ⁅ℂ⁆ g) (N : LieSubalgebra ℂ g)
  (σ : l →ₗ⁅ℂ⁆ Module.End ℂ E)

local notation "F" => parabolicCoinduction j N σ

/-- The enveloping algebra acts on coinduction by right multiplication in
the argument of the linear maps. -/
def parabolicCoinductionAction : U g →ₐ[ℂ] Module.End ℂ F where
  toFun u :=
    { toFun := fun f => ⟨f.1.comp (LinearMap.mulRight ℂ u), by
        refine ⟨fun X w => ?_, fun Y w => ?_⟩
        · change f.1 ((ι ℂ (j X) * w) * u) = σ X (f.1 (w * u))
          rw [mul_assoc]
          exact f.2.1 X _
        · change f.1 ((ι ℂ (Y : g) * w) * u) = 0
          rw [mul_assoc]
          exact f.2.2 Y _⟩
      map_add' _ _ := Subtype.ext rfl
      map_smul' _ _ := Subtype.ext rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    change f.1 (w * 1) = f.1 w
    rw [mul_one]
  map_mul' u w := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply LinearMap.ext
    intro a
    change f.1 (a * (u * w)) = f.1 ((a * u) * w)
    rw [mul_assoc]
  map_zero' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply LinearMap.ext
    intro a
    change f.1 (a * 0) = 0
    rw [mul_zero, map_zero]
  map_add' u w := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply LinearMap.ext
    intro a
    change f.1 (a * (u + w)) = f.1 (a * u) + f.1 (a * w)
    rw [mul_add, map_add]
  commutes' c := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply LinearMap.ext
    intro a
    change f.1 (a * algebraMap ℂ (U g) c) = c • f.1 a
    rw [← Algebra.commutes c a, ← Algebra.smul_def, map_smul]

@[simp] theorem parabolicCoinductionAction_apply (u : U g) (f : F) (w : U g) :
    (parabolicCoinductionAction j N σ u f).1 w = f.1 (w * u) :=
  rfl

/-- The Lie action underlying the enveloping action on coinduction. -/
def parabolicCoinductionLie : g →ₗ⁅ℂ⁆ Module.End ℂ F :=
  (parabolicCoinductionAction j N σ).toLieHom.comp (ι ℂ)

theorem lift_parabolicCoinductionLie :
    lift ℂ (parabolicCoinductionLie j N σ) = parabolicCoinductionAction j N σ :=
  (lift ℂ).apply_symm_apply _

@[simp] theorem parabolicCoinductionLie_apply (X : g) (f : F) (w : U g) :
    (parabolicCoinductionLie j N σ X f).1 w = f.1 (w * ι ℂ X) :=
  rfl

variable (π : g →ₗ⁅ℂ⁆ Module.End ℂ V) (q : V →ₗ[ℂ] E)

/-- A Levi-equivariant linear map killing the positive images extends to
an intertwiner to the coinduced module. -/
def toParabolicCoinduction
    (hq : ∀ X : l, ∀ v, q (π (j X) v) = σ X (q v))
    (hN : ∀ Y : N, ∀ v, q (π (Y : g) v) = 0) : V →ₗ[ℂ] F where
  toFun v :=
    ⟨q.comp ((LinearMap.applyₗ (R := ℂ) v).comp (lift ℂ π).toLinearMap), by
      refine ⟨fun X u => ?_, fun Y u => ?_⟩
      · change q (lift ℂ π (ι ℂ (j X) * u) v) = σ X (q (lift ℂ π u v))
        rw [map_mul, Module.End.mul_apply, lift_ι_apply, hq]
      · change q (lift ℂ π (ι ℂ (Y : g) * u) v) = 0
        rw [map_mul, Module.End.mul_apply, lift_ι_apply, hN]⟩
  map_add' v w := by
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    change q (lift ℂ π u (v + w)) = q (lift ℂ π u v) + q (lift ℂ π u w)
    rw [map_add, map_add]
  map_smul' c v := by
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    change q (lift ℂ π u (c • v)) = c • q (lift ℂ π u v)
    rw [map_smul, map_smul]

@[simp] theorem toParabolicCoinduction_apply
    (hq : ∀ X : l, ∀ v, q (π (j X) v) = σ X (q v))
    (hN : ∀ Y : N, ∀ v, q (π (Y : g) v) = 0) (v : V) (u : U g) :
    (toParabolicCoinduction j N σ π q hq hN v).1 u = q (lift ℂ π u v) :=
  rfl

theorem toParabolicCoinduction_intertwines
    (hq : ∀ X : l, ∀ v, q (π (j X) v) = σ X (q v))
    (hN : ∀ Y : N, ∀ v, q (π (Y : g) v) = 0) (X : g) (v : V) :
    toParabolicCoinduction j N σ π q hq hN (π X v) =
      parabolicCoinductionLie j N σ X (toParabolicCoinduction j N σ π q hq hN v) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro u
  change q (lift ℂ π u (π X v)) = q (lift ℂ π (u * ι ℂ X) v)
  rw [map_mul, Module.End.mul_apply, lift_ι_apply]

theorem toParabolicCoinduction_injective
    (hq : ∀ X : l, ∀ v, q (π (j X) v) = σ X (q v))
    (hN : ∀ Y : N, ∀ v, q (π (Y : g) v) = 0)
    (hs : IsIrreducibleLieRepresentation π) (hne : q ≠ 0) :
    Function.Injective (toParabolicCoinduction j N σ π q hq hN) := by
  let e := toParabolicCoinduction j N σ π q hq hN
  apply LinearMap.ker_eq_bot.mp
  have hstable (X : g) (v : V) (hv : v ∈ LinearMap.ker e) : π X v ∈ LinearMap.ker e := by
    rw [LinearMap.mem_ker] at hv ⊢
    change e (π X v) = 0
    rw [toParabolicCoinduction_intertwines j N σ π q hq hN, hv, map_zero]
  refine (hs.2 _ hstable).resolve_right fun h => hne ?_
  apply LinearMap.ext
  intro v
  have hv : e v = 0 := LinearMap.mem_ker.mp (h ▸ Submodule.mem_top)
  have h := DFunLike.congr_fun (congrArg Subtype.val hv) (1 : U g)
  change q (lift ℂ π (1 : U g) v) = 0 at h
  rwa [map_one, Module.End.one_apply] at h

end Langlands.Algebra
