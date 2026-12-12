import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-! # The boundary for an equivariant homomorphism of commutative groups -/

namespace Langlands.Cohomology.KernelCocycle

variable {Γ A B : Type*} [Group Γ] [CommGroup A] [CommGroup B]
  [MulDistribMulAction Γ A] [MulDistribMulAction Γ B]

/-- The subgroup of fixed elements for the given multiplicative action. -/
def fixed (Γ X : Type*) [Group Γ] [CommGroup X] [MulDistribMulAction Γ X] : Subgroup X where
  carrier := {x | ∀ σ : Γ, σ • x = x}
  one_mem' σ := smul_one σ
  mul_mem' {x y} hx hy σ := by
    rw [smul_mul', hx σ, hy σ]
  inv_mem' {x} hx σ := by
    change σ • x⁻¹ = x⁻¹
    rw [smul_inv', hx σ]

/-- Crossed cocycles on the actual kernel, written as functions into the ambient group. -/
def cocycles (Γ : Type*) [Group Γ] [MulDistribMulAction Γ A] (f : A →* B) :
    Subgroup (Γ → A) where
  carrier := {c | groupCohomology.IsMulCocycle₁ c ∧ ∀ σ, f (c σ) = 1}
  one_mem' := ⟨fun σ τ => by simp, fun σ => map_one f⟩
  mul_mem' {x y} hx hy := by
    refine ⟨fun σ τ => ?_, fun σ => ?_⟩
    · change x (σ * τ) * y (σ * τ) = σ • (x τ * y τ) * (x σ * y σ)
      rw [hx.1 σ τ, hy.1 σ τ, smul_mul']
      ac_rfl
    · change f (x σ * y σ) = 1
      rw [map_mul, hx.2 σ, hy.2 σ, one_mul]
  inv_mem' {x} hx := by
    refine ⟨fun σ τ => ?_, fun σ => ?_⟩
    · change (x (σ * τ))⁻¹ = σ • (x τ)⁻¹ * (x σ)⁻¹
      rw [hx.1 σ τ, smul_inv', mul_inv]
    · change f (x σ)⁻¹ = 1
      rw [map_inv, hx.2 σ, inv_one]

/-- The elements of the ambient group whose image is fixed. -/
abbrev lifts (Γ : Type*) [Group Γ] [MulDistribMulAction Γ B] (f : A →* B) :=
  (fixed Γ B).comap f

variable (f : A →* B) (hf : ∀ (σ : Γ) (x : A), f (σ • x) = σ • f x)

/-- The image of an ambient element that maps to a fixed element. -/
def fixedImage : lifts Γ f →* fixed Γ B :=
  (f.comp (lifts Γ f).subtype).codRestrict (fixed Γ B) fun x => x.property

/-- Restriction of the equivariant homomorphism to fixed elements. -/
def mapFixed : fixed Γ A →* fixed Γ B :=
  (f.comp (fixed Γ A).subtype).codRestrict (fixed Γ B) fun x σ =>
    (hf σ x).symm.trans (congrArg f (x.property σ))

/-- The cocycle of a primitive, with the convention `x / σ(x)`. -/
def boundary : lifts Γ f →* cocycles Γ f where
  toFun x :=
    ⟨fun σ => x.val / σ • x.val, fun σ τ => by
      change x.val / (σ * τ) • x.val = σ • (x.val / τ • x.val) * (x.val / σ • x.val)
      rw [mul_smul, smul_div', mul_comm, div_mul_div_cancel],
      fun σ => by rw [map_div, hf, x.property σ, div_self']⟩
  map_one' := by
    apply Subtype.ext
    funext σ
    change (1 : A) / σ • (1 : A) = 1
    rw [smul_one, div_self']
  map_mul' x y := by
    apply Subtype.ext
    funext σ
    change x.val * y.val / σ • (x.val * y.val) =
      (x.val / σ • x.val) * (y.val / σ • y.val)
    rw [smul_mul', div_mul_div_comm]

/-- The coboundaries obtained from primitives in the kernel. -/
def coboundaries : f.ker →* cocycles Γ f :=
  (boundary f hf).comp
    (f.ker.subtype.codRestrict (lifts Γ f) fun x σ => by
      change σ • f x.val = f x.val
      rw [show f x.val = 1 from x.property, smul_one])

/-- First cohomology in crossed-cocycle coordinates. -/
abbrev firstCohomology := cocycles Γ f ⧸ (coboundaries f hf).range

/-- If the quotient map is surjective and kernel cocycles split in the
ambient group, the boundary identifies the quotient of fixed groups with
the first cohomology of the kernel. -/
def KernelCocycleQuotient : Prop :=
  Function.Surjective f →
  (∀ c : cocycles Γ f, ∃ x : A, ∀ σ, x / σ • x = c.val σ) →
  ∃ e : (fixed Γ B ⧸ (mapFixed f hf).range) ≃* firstCohomology f hf,
    ∀ x : lifts Γ f, e (QuotientGroup.mk (fixedImage f x)) = QuotientGroup.mk (boundary f hf x)

end Langlands.Cohomology.KernelCocycle
