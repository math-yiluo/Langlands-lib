import Langlands.BaseChange.Unitary.UnramifiedPartnerProjection
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! # Scalar norms for partner algebras and their base changes -/

set_option autoImplicit false
noncomputable section

universe u
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary.PartnerProjection

variable {W : Type u} {bar : W → W}
  {R : Type u} [CommRing R] {E : W → Type u} [∀ w, CommRing (E w)] [∀ w, Algebra R (E w)]
  {c : ∀ w, E (bar w) →ₐ[R] E w}

/-- The product with the conjugate is scalar in the whole product. -/
def ScalarNorm (c : ∀ w, E (bar w) →ₐ[R] E w) : Prop :=
  ∀ x : ∀ w, E w, ∃ r : R, ∀ w, x w * c w (x (bar w)) = algebraMap R (E w) r

theorem scalarNorm_of_fixed
    (hc : ∀ (x : ∀ w, E w) w, c w (c (bar w) (x (bar (bar w)))) = x w)
    (h : ∀ x : ∀ w, E w, (∀ w, c w (x (bar w)) = x w) →
      ∃ r : R, ∀ w, x w = algebraMap R (E w) r) : ScalarNorm c := by
  intro x
  apply h (fun w => x w * c w (x (bar w)))
  intro w
  rw [map_mul, hc, mul_comm]

variable (hc : ∀ (x : ∀ w, E w) w, c w (c (bar w) (x (bar (bar w)))) = x w)

include hc in
private theorem norm_add (ht : ScalarTrace c) {x y : ∀ w, E w} {r t : R}
    (hx : ∀ w, x w * c w (x (bar w)) = algebraMap R (E w) r)
    (hy : ∀ w, y w * c w (y (bar w)) = algebraMap R (E w) t) :
    ∃ a : R, ∀ w, (x + y) w * c w ((x + y) (bar w)) = algebraMap R (E w) a := by
  obtain ⟨a,ha⟩ := ht (fun w => x w * c w (y (bar w)))
  refine ⟨r + t + a, fun w => ?_⟩
  simp only [Pi.add_apply, map_add, ← hx, ← hy, ← ha, map_mul, hc]
  ring

include hc in
theorem ScalarNorm.baseChange [Fintype W] [DecidableEq W] (S : Type u) [CommRing S]
    [Algebra R S] (ht : ScalarTrace c) (h : ScalarNorm c) :
    ScalarNorm (E := fun w => S ⊗[R] E w) (bar := bar) (baseChangePartnerConj bar c S) := by
  intro x
  obtain ⟨y,rfl⟩ := (Algebra.TensorProduct.piRight R S S E).surjective x
  induction y using TensorProduct.inductionOn with
  | tmul s y =>
    obtain ⟨r, hr⟩ := h y
    refine ⟨r • (s * s), fun w => ?_⟩
    change (s ⊗ₜ[R] y w) * (s ⊗ₜ[R] c w (y (bar w))) = (r • (s * s)) ⊗ₜ[R] (1 : E w)
    rw [Algebra.TensorProduct.tmul_mul_tmul, hr, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  | add x y hx hy =>
    obtain ⟨r,hr⟩ := hx
    obtain ⟨t,ht'⟩ := hy
    rw [map_add]
    exact norm_add (E := fun w => S ⊗[R] E w) (baseChangePartnerConj_involutive bar c hc S)
      (ht.baseChange S) hr ht'

/-- The conjugation of the coefficient product. -/
def conjugate (c : ∀ w, E (bar w) →ₐ[R] E w) : (∀ w, E w) →ₐ[R] (∀ w, E w) where
  toFun x w := c w (x (bar w))
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' _ _ := funext fun _ => map_mul _ _ _
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  commutes' r := funext fun w => (c w).commutes r


theorem ScalarNorm.units (h : ScalarNorm c) (hi : Function.Injective (algebraMap R (∀ w, E w)))
    (x : (∀ w, E w)ˣ) : ∃ a : Rˣ, x * Units.map (conjugate c : _ →* _) x =
      Units.map (algebraMap R (∀ w, E w) : _ →* _) a := by
  obtain ⟨r,hr⟩ := h x.val
  obtain ⟨t,ht⟩ := h x.inv
  have he : r * t = 1 := by
    apply hi
    rw [map_mul, map_one, ← show x.val * conjugate c x.val = algebraMap R (∀ w, E w) r from funext hr,
      ← show x.inv * conjugate c x.inv = algebraMap R (∀ w, E w) t from funext ht, mul_mul_mul_comm, ← map_mul,
      x.val_inv, map_one, one_mul]
  exact ⟨⟨r,t,he,(mul_comm _ _).trans he⟩, Units.ext (funext hr)⟩

theorem scalar_injective (S : Type u) [CommRing S] [Algebra R S] (i : W)
    [Module.Free R (E i)] [Nontrivial (E i)] :
    Function.Injective (algebraMap S (∀ w, S ⊗[R] E w)) := by
  intro x y he
  exact FaithfulSMul.algebraMap_injective S (S ⊗[R] E i) (congrFun he i)

end Langlands.BaseChange.Unitary.PartnerProjection
