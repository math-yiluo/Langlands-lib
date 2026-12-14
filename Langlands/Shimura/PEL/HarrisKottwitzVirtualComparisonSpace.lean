import Langlands.Shimura.PEL.HarrisKottwitzVirtualFixedComparison
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The space of comparisons with prescribed descent -/

noncomputable section

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualWitt

open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

/-- The two semilinear operators to compare, together with the actions and
the rational endomorphism prescribing descent at the given period. -/
structure Comparison (J L V S A : Type) [Field J] [Field L] [Algebra J L]
    [AddCommGroup V] [Module J V] [AddCommGroup S] [Module L S] (r : ℕ) where
  τ : J ≃+* J
  σ : L ≃+* L
  compat : ∀ a, σ (algebraMap J L a) = algebraMap J L (τ a)
  Φ : V →ₛₗ[τ.toRingHom] V
  F : S →ₛₗ[σ.toRingHom] S
  ontoΦ : Function.Surjective Φ
  ontoF : Function.Surjective F
  π : S →ₗ[L] S
  left : A → V → V
  right : A → S → S
  commπ : Function.Commute F π
  commΦ : ∀ a, Function.Commute Φ (left a)
  commF : ∀ a, Function.Commute F (right a)

namespace Comparison

variable {J L V S A : Type} [Field J] [Field L] [Algebra J L]
    [AddCommGroup V] [Module J V] [AddCommGroup S] [Module L S]
    {r : ℕ} (D : Comparison J L V S A r)

/-- Comparisons satisfying the action and descent equations, before requiring
that the one-step Frobenius equation holds. -/
def space : Submodule L (V →ₗ[J] Module.Dual L S) where
  carrier := { η | (∀ a x z, η (D.left a x) z = η x (D.right a z)) ∧
    ∀ x z, η (D.Φ^[r] x) (D.π z) = η x z }
  add_mem' := by
    rintro f g ⟨fa, fd⟩ ⟨ga, gd⟩
    exact ⟨fun a x z => congrArg₂ (· + ·) (fa a x z) (ga a x z),
      fun x z => congrArg₂ (· + ·) (fd x z) (gd x z)⟩
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c f ⟨fa, fd⟩
    exact ⟨fun a x z => congrArg (c * ·) (fa a x z), fun x z => congrArg (c * ·) (fd x z)⟩

private def step (η : D.space) : V →ₗ[J] Module.Dual L S where
  toFun x :=
    { toFun := fun z => D.σ.symm (η.val (D.Φ x) (D.F z))
      map_add' := by intros; simp only [map_add]
      map_smul' := by
        intro c z
        rw [map_smulₛₗ, map_smul, smul_eq_mul, map_mul]
        exact congrArg (· * _) (D.σ.symm_apply_apply c) }
  map_add' := by
    intro x y
    ext z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]
  map_smul' := by
    intro a x
    ext z
    change D.σ.symm (η.val (D.Φ (a • x)) (D.F z)) = a • D.σ.symm (η.val (D.Φ x) (D.F z))
    rw [map_smulₛₗ, map_smul, LinearMap.smul_apply, Algebra.smul_def, Algebra.smul_def, map_mul]
    exact congrArg (· * _) ((congrArg D.σ.symm (D.compat a).symm).trans (D.σ.symm_apply_apply _))

/-- Pull back a comparison by both Frobenius operators and undo Frobenius
on the value. The fixed point equation is the one-step frame equation. -/
def operator : D.space →ₛₗ[D.σ.symm.toRingHom] D.space where
  toFun η := ⟨D.step η, by
    constructor
    · intro a x z
      apply congrArg D.σ.symm
      rw [D.commΦ a x, D.commF a z, η.property.1]
    · intro x z
      apply congrArg D.σ.symm
      rw [D.commπ z, Function.iterate_succ_apply' D.Φ r x |>.symm,
        Function.iterate_succ_apply, η.property.2]⟩
  map_add' := by
    intro η ξ
    apply Subtype.ext
    ext x z
    exact map_add D.σ.symm (η.val (D.Φ x) (D.F z)) (ξ.val (D.Φ x) (D.F z))
  map_smul' := by
    intro c η
    apply Subtype.ext
    ext x z
    exact map_mul D.σ.symm c (η.val (D.Φ x) (D.F z))

theorem operator_apply (η : D.space) (x : V) (z : S) :
    (D.operator η).val x z = D.σ.symm (η.val (D.Φ x) (D.F z)) := rfl

theorem iterate_period (η : D.space) (x : V) (z : S) :
    (D.operator^[r] η).val x (D.π z) = D.σ.symm^[r] (η.val x (D.F^[r] z)) := by
  have he (n : ℕ) (x : V) (z : S) : (D.operator^[n] η).val x z =
      D.σ.symm^[n] (η.val (D.Φ^[n] x) (D.F^[n] z)) := by
    induction n generalizing x z with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', operator_apply, ih, Function.iterate_succ_apply',
        Function.iterate_succ_apply, Function.iterate_succ_apply]
  rw [he, D.commπ.iterate_left r z, η.property.2]

theorem operator_injective : Function.Injective D.operator := by
  intro η ξ h
  apply Subtype.ext
  ext x z
  obtain ⟨x, rfl⟩ := D.ontoΦ x
  obtain ⟨z, rfl⟩ := D.ontoF z
  exact D.σ.symm.injective (congrArg (fun f : D.space => f.val x z) h)

/-- Extension to the full scalar field, linear in the parameter. -/
def extend : D.space →ₗ[L] (L ⊗[J] V →ₗ[L] Module.Dual L S) :=
  (LinearMap.liftBaseChangeEquiv L).toLinearMap.comp D.space.subtype

variable [FiniteDimensional J V] [FiniteDimensional L S]

theorem operator_surjective : Function.Surjective D.operator := by
  have : RingHomInvPair D.σ.symm.toRingHom D.σ.toRingHom := RingHomInvPair.of_ringEquiv D.σ.symm
  have : RingHomInvPair D.σ.toRingHom D.σ.symm.toRingHom := RingHomInvPair.of_ringEquiv D.σ
  let : AddCommGroup D.space := Module.addCommMonoidToAddCommGroup L
  have : FiniteDimensional L D.space := Module.Finite.of_injective D.extend
    ((LinearMap.liftBaseChangeEquiv (R := J) (M := V) (N := Module.Dual L S) L).injective.comp
      D.space.injective_subtype)
  let e := LinearEquiv.ofInjective D.operator D.operator_injective
  have he := rank_eq_of_equiv_equiv (D.σ.symm : L → L) e.toAddEquiv D.σ.symm.bijective
    (fun c m => e.map_smulₛₗ c m)
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (congrArg Cardinal.toNat he.symm))

omit [FiniteDimensional L S] in
/-- Select a Frobenius-compatible frame from a comparison with the prescribed
descent once the fixed parameters span. -/
theorem exists_frame [CharZero L]
    (hspan : Submodule.span L {η : D.space | D.operator η = η} = ⊤)
    (η : D.space) (hη : Function.Bijective (D.extend η)) :
    ∃ ξ : D.space, Function.Bijective (D.extend ξ) ∧ Function.Injective ξ.val ∧
      Submodule.span L (Set.range ξ.val) = ⊤ ∧
      ∀ x z, ξ.val (D.Φ x) (D.F z) = D.σ (ξ.val x z) := by
  let : AddCommGroup D.space := Module.addCommMonoidToAddCommGroup L
  obtain ⟨ξ, h, hξ⟩ := exists_fixed_bijective (K := L) (H := D.space) (E := L ⊗[J] V) (F := Module.Dual L S) D.operator.toAddMonoidHom hspan D.extend η hη
  refine ⟨ξ, hξ, ?_, ?_, ?_⟩
  · intro x y he
    apply sub_eq_zero.mp
    suffices (1 : L) ⊗ₜ[J] (x - y) = 0 by simpa using this
    apply hξ.injective
    change ξ.val.liftBaseChange L _ = _
    rw [LinearMap.liftBaseChange_one_tmul, map_sub, he, sub_self, map_zero]
  · change Submodule.span L (LinearMap.range ξ.val : Set (Module.Dual L S)) = ⊤
    rw [← LinearMap.range_liftBaseChange]
    exact LinearMap.range_eq_top.mpr hξ.surjective
  · intro x z
    apply D.σ.symm.injective
    rw [RingEquiv.symm_apply_apply]
    exact congrArg (fun f : D.space => f.val x z) h

end Comparison
end Langlands.Shimura.PEL.KottwitzPointCount.VirtualWitt
