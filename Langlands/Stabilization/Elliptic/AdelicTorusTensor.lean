import Langlands.Stabilization.Elliptic.AdelicTorusScalars
import Langlands.Stabilization.Elliptic.AdelicTorusCoordinates

/-! # Tensor interpolation with a finite free Galois lattice -/

noncomputable section

universe u

open scoped TensorProduct
open Filter

namespace Langlands.Stabilization.Elliptic.AdelicLocalization

open Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section
variable {R : Type u} [CommRing R]
variable {G D I : Type u} [Group G] [AddCommGroup D] [Module R D]
  [Fintype I] [DecidableEq I] (ρ : Representation R G D) (e : D ≃ₗ[R] (I → R))

section

variable (A : Type u) [AddCommGroup A] [Module R A]

/-- Coordinates at a conjugate embedding use the correspondingly translated basis. -/
def tuple (g : G) : A ⊗[R] D ≃ₗ[R] (I → A) :=
  let r : D ≃ₗ[R] D := LinearEquiv.ofLinearMap (ρ g⁻¹) (ρ g)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
  (TensorProduct.congr (LinearEquiv.refl R A) (r.trans e)).trans
    (TensorProduct.piScalarRight R R A I)

theorem tuple_tmul (g : G) (a : A) (d : D) (i : I) :
    tuple ρ e A g (a ⊗ₜ[R] d) i = e (ρ g⁻¹ d) i • a := by
  simp [tuple]

variable {A} {B : Type u} [AddCommGroup B] [Module R B]

theorem tuple_map (g h : G) (f : A →ₗ[R] B) (x : A ⊗[R] D) (i : I) :
    tuple ρ e B (g * h) (TensorProduct.map f (ρ g) x) i = f (tuple ρ e A h x i) := by
  induction x with
  | tmul a b =>
    rw [TensorProduct.map_tmul, tuple_tmul, tuple_tmul, map_smul, ← Module.End.mul_apply,
      ← map_mul, mul_inv_rev, inv_mul_cancel_right]
  | add _ _ hx hy => simp only [map_add, Pi.add_apply, hx, hy]

theorem tuple_map_id (g : G) (f : A →ₗ[R] B) (x : A ⊗[R] D) (i : I) :
    tuple ρ e B g (TensorProduct.map f LinearMap.id x) i = f (tuple ρ e A g x i) := by
  simpa only [one_mul, map_one, Module.End.one_eq_id] using tuple_map ρ e 1 g f x i

end

end

variable {D I : Type u} [AddCommGroup D]
  [Fintype I] [DecidableEq I] (e : D ≃ₗ[Z.{u}] (I → Z.{u}))
variable (F E : Type u) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
  (δ : Representation Z.{u} Gal(E/F) D)

abbrev tInc (D : Type u) [AddCommGroup D] (v : FinPl F) :=
  TensorProduct.map (uInc F E v) (LinearMap.id (M := D))

abbrev tAt (p : Pl F) (g : Gal(E/F)) := TensorProduct.map (uAt F E p g) (δ g)

section

include e δ in
theorem tInc_injective (v : FinPl F) : Function.Injective (tInc F E D v) := by
  intro x y h
  apply (tuple δ e _ 1).injective
  funext i
  apply uInc_injective F E v
  rw [← tuple_map_id, ← tuple_map_id]
  exact congrArg (fun z => tuple δ e _ 1 z i) h

theorem eventually_tAt (x : Additive (E ⊗[F] Adeles F)ˣ ⊗[Z.{u}] D) (g : Gal(E/F)) :
    ∀ᶠ v in cofinite, tAt F E δ (.inl v) g x ∈ LinearMap.range (tInc F E D v) := by
  induction x with
  | tmul a b =>
    filter_upwards [eventually_uAt F E a g] with v hv
    obtain ⟨u, hu⟩ := hv
    refine ⟨u ⊗ₜ[Z.{u}] δ g b, ?_⟩
    simp only [tAt, tInc, TensorProduct.map_tmul, hu, LinearMap.id_apply]
  | add _ _ hx hy =>
    filter_upwards [hx, hy] with v h k
    rw [map_add]
    exact Submodule.add_mem _ h k

variable [IsGalois F E]

abbrev tAct (p : Pl F) (τ : Γ F p) := TensorProduct.map (uAct F p τ) (δ (d F E p τ))

include e in
theorem tAt_ext {x y : Additive (E ⊗[F] Adeles F)ˣ ⊗[Z.{u}] D}
    (h : ∀ p g, tAt F E δ p g x = tAt F E δ p g y) : x = y := by
  apply (tuple δ e _ 1).injective
  funext i
  apply uAt_ext F E
  intro p g
  rw [← tuple_map, ← tuple_map, mul_one]
  exact congrArg (fun z => tuple δ e _ g z i) (h p g)

include e in
theorem tAt_glue (f : ∀ p, Gal(E/F) → Additive (Ω F p)ˣ ⊗[Z.{u}] D)
    (he : ∀ p (τ : Γ F p) g, tAct F E δ p τ (f p g) = f p (d F E p τ * g))
    (hi : ∀ᶠ v in cofinite, ∀ g, f (.inl v) g ∈ LinearMap.range (tInc F E D v)) :
    ∃ x : Additive (E ⊗[F] Adeles F)ˣ ⊗[Z.{u}] D, ∀ p g, tAt F E δ p g x = f p g := by
  let c (i : I) (p : Pl F) (g : Gal(E/F)) := tuple δ e _ g (f p g) i
  have hc (i : I) (p : Pl F) (τ : Γ F p) (g : Gal(E/F)) :
      uAct F p τ (c i p g) = c i p (d F E p τ * g) := by
    dsimp only [c]
    rw [← he]
    exact (tuple_map δ e _ _ _ _ _).symm
  have hc' (i : I) : ∀ᶠ v in cofinite, ∀ g,
      c i (.inl v) g ∈ LinearMap.range (uInc F E v) := by
    filter_upwards [hi] with v hv
    intro g
    obtain ⟨y, hy⟩ := hv g
    refine ⟨tuple δ e _ g y i, ?_⟩
    dsimp only [c]
    rw [← hy]
    exact (tuple_map_id δ e _ _ _ _).symm
  choose y hy using fun i => uAt_glue F E (c i) (hc i) (hc' i)
  refine ⟨(tuple δ e _ 1).symm y, fun p g => ?_⟩
  apply (tuple δ e _ g).injective
  funext i
  have h := tuple_map δ e g 1 (uAt F E p g) ((tuple δ e _ 1).symm y) i
  rw [mul_one, LinearEquiv.apply_symm_apply, hy] at h
  exact h

end

end Langlands.Stabilization.Elliptic.AdelicLocalization
