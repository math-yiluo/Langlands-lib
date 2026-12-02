import Langlands.Shimura.PEL.TraceSimilitudes

/-! # Alternating forms on a regular PEL module -/

noncomputable section

universe u v

namespace Langlands.Shimura.PEL

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]

/-- Twist a form on the left regular module by right multiplication in its
first variable. -/
def regularFormTwist (ψ : LinearMap.BilinForm k A) (s : Aˣ) : LinearMap.BilinForm k A :=
  ψ.compLeft (LinearMap.mulRight k (s : A))

@[simp]
theorem regularFormTwist_apply (ψ : LinearMap.BilinForm k A) (s : Aˣ) (x y : A) :
    regularFormTwist ψ s x y = ψ (x * (s : A)) y := rfl

variable (τ σ : AlgebraInvolution k A) (ψ : LinearMap.BilinForm k A)
  (hleft : FormRespectsInvolution τ ψ)
  (hright : ∀ b x y : A, ψ (x * b) y = ψ x (y * σ b))

include hleft in
/-- Twisting preserves the prescribed adjoint of the left action. -/
theorem regularFormTwist_respectsInvolution (s : Aˣ) :
    FormRespectsInvolution τ (regularFormTwist ψ s) := by
  intro b x y
  change ψ ((b * x) * (s : A)) y = ψ (x * (s : A)) (τ b * y)
  simpa only [mul_assoc, smul_eq_mul] using hleft b (x * (s : A)) y

/-- Since the twist is an automorphism in the first variable, it preserves
nondegeneracy. -/
theorem regularFormTwist_nondegenerate (hψ : ψ.Nondegenerate) (s : Aˣ) :
    (regularFormTwist ψ s).Nondegenerate := by
  constructor
  · intro x hx
    have hz : x * (s : A) = 0 := hψ.1 _ hx
    apply (s.mulRightLinearEquiv A).injective
    change x * (s : A) = 0 * (s : A)
    simpa only [zero_mul] using hz
  · intro y hy
    apply hψ.2 y
    intro x
    obtain ⟨z, rfl⟩ := (s.mulRightLinearEquiv A).surjective x
    exact hy z

include hright in
/-- Alternation forces a twist unit to be fixed by the right adjoint. -/
theorem regularFormTwist_rightAdjoint_fixed (hψ : ψ.Nondegenerate) (halt : ψ.IsAlt)
    (s : Aˣ) (hs : (regularFormTwist ψ s).IsAlt) : σ (s : A) = (s : A) := by
  apply sub_eq_zero.mp
  apply hψ.2
  intro x
  rw [map_sub, sub_eq_zero]
  calc
    ψ x (σ (s : A)) = regularFormTwist ψ s x 1 := by
      rw [regularFormTwist_apply, hright, one_mul]
    _ = -regularFormTwist ψ s 1 x := (hs.neg_eq 1 x).symm
    _ = ψ x (s : A) := by
      rw [regularFormTwist_apply, one_mul, halt.neg_eq]

include hright in
/-- A symmetric twist unit gives an alternating form in characteristic
other than two. -/
theorem regularFormTwist_isAlt [NeZero (2 : k)] (halt : ψ.IsAlt) (s : Aˣ)
    (hs : σ (s : A) = (s : A)) : (regularFormTwist ψ s).IsAlt := by
  intro x
  change ψ (x * (s : A)) x = 0
  have hneg : ψ (x * (s : A)) x = -ψ (x * (s : A)) x := calc
    ψ (x * (s : A)) x = ψ x (x * (s : A)) := by
      rw [hright (s : A) x x, hs]
    _ = _ := (halt.neg_eq (x * (s : A)) x).symm
  have htwo : (2 : k) * ψ (x * (s : A)) x = 0 := by
    rw [two_mul, add_eq_zero_iff_eq_neg]
    exact hneg
  exact (mul_eq_zero.mp htwo).resolve_left (NeZero.ne _)

include hleft hright in
/-- With the left adjoint fixed, every nondegenerate alternating form differs
from the reference form by exactly one symmetric unit of the right adjoint. -/
theorem existsUnique_regularFormTwist [FiniteDimensional k A]
    (hψ : ψ.Nondegenerate) (halt : ψ.IsAlt)
    (φ : LinearMap.BilinForm k A) (hφ : φ.Nondegenerate) (hφalt : φ.IsAlt)
    (hφleft : FormRespectsInvolution τ φ) :
    ∃! s : Aˣ, σ (s : A) = (s : A) ∧ φ = regularFormTwist ψ s := by
  let e := (φ.toDual hφ).trans (ψ.toDual hψ).symm
  have he (x y : A) : ψ (e x) y = φ x y := by
    change ψ.toDual hψ (e x) y = φ.toDual hφ x y
    exact congrArg (fun l : Module.Dual k A => l y)
      ((ψ.toDual hψ).apply_symm_apply ((φ.toDual hφ) x))
  have hcomm (b x : A) : e (b * x) = b * e x := by
    apply (ψ.toDual hψ).injective
    ext y
    change ψ (e (b * x)) y = ψ (b * e x) y
    calc
      ψ (e (b * x)) y = φ (b * x) y := he _ _
      _ = φ x (τ b * y) := hφleft b x y
      _ = ψ (e x) (τ b * y) := (he _ _).symm
      _ = ψ (b * e x) y := (hleft b _ _).symm
  let eA : A ≃ₗ[A] A :=
    { toEquiv := e.toEquiv, map_add' := e.map_add, map_smul' := hcomm }
  let s := selfEquivUnit eA
  have hform : φ = regularFormTwist ψ s := by
    ext x y
    change φ x y = ψ (x * eA 1) y
    rw [← selfEquiv_apply eA x]
    exact (he x y).symm
  have hs : (regularFormTwist ψ s).IsAlt := hform ▸ hφalt
  refine ⟨s, ⟨regularFormTwist_rightAdjoint_fixed σ ψ hright hψ halt s hs, hform⟩, ?_⟩
  intro t ht
  apply Units.ext
  apply (ψ.toDual hψ).injective
  ext y
  change ψ (t : A) y = ψ (s : A) y
  simpa only [regularFormTwist_apply, one_mul] using
    congrArg (fun B : LinearMap.BilinForm k A => B 1 y) (ht.2.symm.trans hform)

include hright in
/-- For twisted forms, right multiplication transports the two forms with
multiplier `c` exactly when the corresponding units satisfy the congruence
by `g` and its right adjoint. -/
theorem regularFormTwist_similitude_iff (hψ : ψ.Nondegenerate) (s t g : Aˣ) (c : kˣ) :
    (∀ x y : A, regularFormTwist ψ s (x * (g : A)) (y * (g : A)) =
      (c : k) * regularFormTwist ψ t x y) ↔
    (g : A) * (s : A) * σ (g : A) = (t : A) * algebraMap k A (c : k) := by
  have hcongr (x y : A) :
      regularFormTwist ψ s (x * (g : A)) (y * (g : A)) =
        ψ (x * ((g : A) * (s : A) * σ (g : A))) y := by
    calc
      _ = ψ (((x * (g : A)) * (s : A)) * σ (g : A)) y := by
        rw [regularFormTwist_apply, hright (σ (g : A)) ((x * (g : A)) * (s : A)) y,
          σ.apply_apply]
      _ = _ := by simp only [mul_assoc]
  have hscale (x y : A) :
      ψ (x * ((t : A) * algebraMap k A (c : k))) y =
        (c : k) * regularFormTwist ψ t x y := by
    rw [← mul_assoc, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
      map_smul, LinearMap.smul_apply, smul_eq_mul, regularFormTwist_apply]
  simp only [hcongr, ← hscale]
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply hψ.1
    intro y
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    simpa only [one_mul] using h 1 y
  · intro h x y
    rw [h]

end Langlands.Shimura.PEL
