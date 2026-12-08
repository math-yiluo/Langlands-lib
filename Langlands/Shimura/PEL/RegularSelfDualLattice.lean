import Langlands.Shimura.PEL.RegularSkewForms

/-!
# Comparing self-dual lattices in a regular PEL module
-/

noncomputable section

namespace Langlands.Shimura.PEL

variable {R k A : Type*} [CommRing R] [Field k] [Ring A]
  [Algebra R k] [Algebra k A] [Algebra R A]

/-- A right multiplication isometry between two lattices in the left regular module. -/
structure RightLatticeIsometry (Λ Λ' : Submodule R A) (ψ φ : LinearMap.BilinForm k A) where
  unit : Aˣ
  mem_iff (x : A) : x * (unit : A) ∈ Λ' ↔ x ∈ Λ
  isometry (x y : A) : φ (x * (unit : A)) (y * (unit : A)) = ψ x y

variable [FiniteDimensional k A]

/-- A left-equivariant lattice identification can be made isometric by normalizing the
self-adjoint unit that measures the difference between the two self-dual forms. -/
theorem nonempty_rightLatticeIsometry_of_normalization
    (τ σ : AlgebraInvolution k A) (Λ Λ' : Submodule R A) (ψ φ : LinearMap.BilinForm k A)
    (hψ : ψ.Nondegenerate) (hφ : φ.Nondegenerate) (hψalt : ψ.IsAlt) (hφalt : φ.IsAlt)
    (hψleft : FormRespectsInvolution τ ψ) (hφleft : FormRespectsInvolution τ φ)
    (hψright : ∀ b x y : A, ψ (x * b) y = ψ x (y * σ b))
    (hΛ : ∀ x, x ∈ Λ ↔ ∀ y ∈ Λ, ψ x y ∈ (algebraMap R k).range)
    (hΛ' : ∀ x, x ∈ Λ' ↔ ∀ y ∈ Λ', φ x y ∈ (algebraMap R k).range)
    (e : Aˣ) (he : ∀ x : A, x * (e : A) ∈ Λ' ↔ x ∈ Λ)
    (hnorm : ∀ s : Aˣ, σ (s : A) = (s : A) →
      (∀ x : A, x * (s : A) ∈ Λ ↔ x ∈ Λ) →
      ∃ g : Aˣ, (∀ x : A, x * (g : A) ∈ Λ ↔ x ∈ Λ) ∧
        (g : A) * (s : A) * σ (g : A) = 1) :
    Nonempty (RightLatticeIsometry Λ Λ' ψ φ) := by
  let f := e.mulRightLinearEquiv k
  let χ : LinearMap.BilinForm k A := (φ.compLeft f.toLinearMap).compRight f.toLinearMap
  have hχ (x y : A) : χ x y = φ (f x) (f y) := rfl
  have hf (x : A) : f x = x * (e : A) := rfl
  have hχnd : χ.Nondegenerate := by
    constructor
    · intro x hx
      apply f.injective
      rw [map_zero]
      apply hφ.1
      intro z
      obtain ⟨y, rfl⟩ := f.surjective z
      exact hx y
    · intro y hy
      apply f.injective
      rw [map_zero]
      apply hφ.2
      intro z
      obtain ⟨x, rfl⟩ := f.surjective z
      exact hy x
  have hχalt : χ.IsAlt := fun x => hφalt (f x)
  have hχleft : FormRespectsInvolution τ χ := by
    intro b x y
    simpa only [hχ, hf, mul_assoc, smul_eq_mul] using hφleft b (f x) (f y)
  have hχΛ (x : A) : x ∈ Λ ↔ ∀ y ∈ Λ, χ x y ∈ (algebraMap R k).range := by
    rw [← he x, hΛ']
    constructor
    · intro h y hy
      exact h (f y) ((he y).mpr hy)
    · intro h z hz
      obtain ⟨y, rfl⟩ := f.surjective z
      exact h y ((he y).mp hz)
  obtain ⟨s, ⟨hs, htwist⟩, _⟩ :=
    existsUnique_regularFormTwist τ σ ψ hψleft hψright hψ hψalt χ hχnd hχalt hχleft
  have hsΛ (x : A) : x * (s : A) ∈ Λ ↔ x ∈ Λ := by
    rw [hΛ (x * (s : A)), hχΛ x, htwist]
    rfl
  obtain ⟨g, hg, hnormg⟩ := hnorm s hs hsΛ
  refine ⟨⟨g * e, fun x => ?_, fun x y => ?_⟩⟩
  · rw [Units.val_mul, ← mul_assoc, he, hg]
  · calc
      φ (x * (↑(g * e) : A)) (y * (↑(g * e) : A)) =
          χ (x * (g : A)) (y * (g : A)) := by
        rw [hχ, hf, hf, Units.val_mul, mul_assoc, mul_assoc]
      _ = ψ ((x * (g : A) * (s : A)) * σ (g : A)) y := by
        rw [htwist, regularFormTwist_apply, hψright (σ (g : A)), σ.apply_apply]
      _ = ψ (x * ((g : A) * (s : A) * σ (g : A))) y := by simp only [mul_assoc]
      _ = ψ x y := by rw [hnormg, mul_one]

/-- Choose the right multiplication isometry supplied by integral unit normalization. -/
def rightLatticeIsometryOfNormalization
    (τ σ : AlgebraInvolution k A) (Λ Λ' : Submodule R A) (ψ φ : LinearMap.BilinForm k A)
    (hψ : ψ.Nondegenerate) (hφ : φ.Nondegenerate) (hψalt : ψ.IsAlt) (hφalt : φ.IsAlt)
    (hψleft : FormRespectsInvolution τ ψ) (hφleft : FormRespectsInvolution τ φ)
    (hψright : ∀ b x y : A, ψ (x * b) y = ψ x (y * σ b))
    (hΛ : ∀ x, x ∈ Λ ↔ ∀ y ∈ Λ, ψ x y ∈ (algebraMap R k).range)
    (hΛ' : ∀ x, x ∈ Λ' ↔ ∀ y ∈ Λ', φ x y ∈ (algebraMap R k).range)
    (e : Aˣ) (he : ∀ x : A, x * (e : A) ∈ Λ' ↔ x ∈ Λ)
    (hnorm : ∀ s : Aˣ, σ (s : A) = (s : A) →
      (∀ x : A, x * (s : A) ∈ Λ ↔ x ∈ Λ) →
      ∃ g : Aˣ, (∀ x : A, x * (g : A) ∈ Λ ↔ x ∈ Λ) ∧
        (g : A) * (s : A) * σ (g : A) = 1) :
    RightLatticeIsometry Λ Λ' ψ φ :=
  (nonempty_rightLatticeIsometry_of_normalization τ σ Λ Λ' ψ φ hψ hφ hψalt hφalt
    hψleft hφleft hψright hΛ hΛ' e he hnorm).some

end Langlands.Shimura.PEL
