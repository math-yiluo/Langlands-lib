import Langlands.Topology.ComplexCharacterExtension
import Mathlib.Algebra.Module.Torsion.Basic

/-! # Lifting an endoscopic torus element through the dual simply connected cover

The lattice calculation for Kaletha, *Global rigid inner forms*, §4.2. The
choice over the adjoint image is made before the local central adjustments.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.DualTorusLift

open Multiplicative

universe u v

variable {Y : Type u} {A : Type v} [AddCommGroup Y] [AddCommGroup A]
  (R : Submodule ℤ Y) (p : Y →ₗ[ℤ] A)

/-- Character lattice of the connected dual center. In the application `R`
is the coroot lattice inside the cocharacter lattice `Y`. -/
abbrev FreePart := (Y ⧸ R) ⧸ Submodule.torsion ℤ (Y ⧸ R)

def freeProjection : Y →ₗ[ℤ] FreePart R :=
  (Submodule.torsion ℤ (Y ⧸ R)).mkQ.comp R.mkQ

/-- The lattice map dual to multiplication of the simply connected dual torus
and the connected dual center. -/
def joint : Y →ₗ[ℤ] A × FreePart R := p.prod (freeProjection R)

theorem freeProjection_zero {x : Y} (hx : x ∈ R) : freeProjection R x = 0 := by
  have he : R.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero R).mpr hx
  rw [freeProjection, LinearMap.comp_apply, he, map_zero]

theorem joint_injective [Module.IsTorsionFree ℤ Y] (hp : ∀ x ∈ R, p x = 0 → x = 0) :
    Function.Injective (joint R p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have h₁ : p x = 0 := congrArg Prod.fst hx
  have h₂ : R.mkQ x ∈ Submodule.torsion ℤ (Y ⧸ R) :=
    (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.snd hx)
  obtain ⟨n, hn⟩ := h₂
  change (n : ℤ) • R.mkQ x = 0 at hn
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hn
  apply smul_right_injective Y (nonZeroDivisors.coe_ne_zero n)
  change (n : ℤ) • x = (n : ℤ) • (0 : Y)
  rw [smul_zero]
  exact hp _ hn (by rw [map_smul, h₁, smul_zero])

/-- A point in the simply connected dual torus above the prescribed adjoint
image. Only the restriction to the coroot lattice is fixed. -/
def Above (s : Multiplicative Y →* ℂˣ) (t : Multiplicative A →* ℂˣ) : Prop :=
  ∀ x ∈ R, t (ofAdd (p x)) = s (ofAdd x)

/-- The two central factors of a point trivial on the coroot lattice. -/
structure Factors (y : Multiplicative Y →* ℂˣ) where
  sc : Multiplicative A →* ℂˣ
  connected : Multiplicative (FreePart R) →* ℂˣ
  central : ∀ x ∈ R, sc (ofAdd (p x)) = 1
  product : ∀ x, sc (ofAdd (p x)) * connected (ofAdd (freeProjection R x)) = y (ofAdd x)

variable [Module.IsTorsionFree ℤ Y] (hp : ∀ x ∈ R, p x = 0 → x = 0)

include hp in
/-- Extend the given character across the joint injection and restrict it to
each factor of the product. -/
theorem exists_product (s : Multiplicative Y →* ℂˣ) :
    ∃ (t : Multiplicative A →* ℂˣ) (z : Multiplicative (FreePart R) →* ℂˣ),
      ∀ x, t (ofAdd (p x)) * z (ofAdd (freeProjection R x)) = s (ofAdd x) := by
  obtain ⟨χ, hχ⟩ := Langlands.Topology.exists_complex_character_extension
    (joint R p).toAddMonoidHom.toMultiplicative (joint_injective R p hp) s
  let l : A →+ A × FreePart R := AddMonoidHom.inl _ _
  let r : FreePart R →+ A × FreePart R := AddMonoidHom.inr _ _
  refine ⟨χ.comp l.toMultiplicative, χ.comp r.toMultiplicative, fun x => ?_⟩
  change χ (ofAdd (p x, 0)) * χ (ofAdd (0, freeProjection R x)) = _
  rw [← map_mul, ← ofAdd_add, Prod.mk_add_mk, add_zero, zero_add]
  exact DFunLike.congr_fun hχ (ofAdd x)

include hp in
theorem exists_above (s : Multiplicative Y →* ℂˣ) : ∃ t, Above R p s t := by
  obtain ⟨t, z, he⟩ := exists_product R p hp s
  refine ⟨t, fun x hx => ?_⟩
  simpa only [freeProjection_zero R hx, ofAdd_zero, map_one, mul_one] using he x

include hp in
theorem factors_nonempty {y : Multiplicative Y →* ℂˣ} (hy : ∀ x ∈ R, y (ofAdd x) = 1) :
    Nonempty (Factors R p y) := by
  obtain ⟨t, z, he⟩ := exists_product R p hp y
  refine ⟨t, z, fun x hx => ?_, he⟩
  simpa only [freeProjection_zero R hx, ofAdd_zero, map_one, mul_one, hy x hx] using he x

/-- Restriction of the simply connected point to the original dual torus. -/
def derived (t : Multiplicative A →* ℂˣ) : Multiplicative Y →* ℂˣ :=
  t.comp p.toAddMonoidHom.toMultiplicative

/-- The local central element to factor once `t` has been chosen globally. -/
def adjustment (s : Multiplicative Y →* ℂˣ) (t : Multiplicative A →* ℂˣ)
    (u : Multiplicative Y →* ℂˣ) := u * s * (derived p t)⁻¹

variable {s : Multiplicative Y →* ℂˣ} {t : Multiplicative A →* ℂˣ}
  (ht : Above R p s t) {u : Multiplicative Y →* ℂˣ} (hu : ∀ x ∈ R, u (ofAdd x) = 1)

include hp ht hu in
theorem adjustment_factors : Nonempty (Factors R p (adjustment p s t u)) := by
  apply factors_nonempty R p hp
  intro x hx
  change u (ofAdd x) * s (ofAdd x) * (t (ofAdd (p x)))⁻¹ = 1
  rw [hu x hx, ht x hx, one_mul, mul_inv_cancel]

omit [Module.IsTorsionFree ℤ Y] in
theorem adjusted_image (c : Factors R p (adjustment p s t u)) (x : Y) :
    (t * c.sc) (ofAdd (p x)) * c.connected (ofAdd (freeProjection R x)) =
      u (ofAdd x) * s (ofAdd x) := by
  rw [MonoidHom.mul_apply, mul_assoc, c.product]
  change t (ofAdd (p x)) * (u (ofAdd x) * s (ofAdd x) * (t (ofAdd (p x)))⁻¹) = _
  rw [mul_comm, inv_mul_cancel_right]

end Langlands.Endoscopy.Rigid.Global.DualTorusLift
