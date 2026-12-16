import Mathlib.FieldTheory.KrullTopology
import Mathlib.LinearAlgebra.FixedSubmodule
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # Monodromy and conductor of a pointed geometric fibre

Ngô, *Le lemme fondamental pour les algèbres de Lie*, (3.7.3)–(3.7.4),
printed p. 47, and §5.7, printed p. 102.
-/

set_option autoImplicit false
noncomputable section

universe u v w z t s

namespace Langlands.Ngo.Local

section Orbit

variable (F : Type u) [Field F] {Ω : Type v} [Field Ω] [Algebra F Ω]
  {K : Type w} [Field K] [Algebra K Ω] {A : Type z} [CommRing A] [Algebra K A]
  {W : Type t} [Group W] (ρ : W →* (A →ₐ[K] A)) (x : A →ₐ[K] Ω)

/-- Each Galois translate of `x` belongs to its free right orbit.
The left action on functions gives a right action on geometric points. -/
def HasFreeOrbit : Prop :=
  ∀ σ : Gal(Ω/F), ∃! w : W, ∀ a : A, σ (x a) = x (ρ w a)

/-- The homomorphism determined by `σ x = x ∘ ρ (π σ)`. -/
def monodromy (h : HasFreeOrbit F ρ x) : Gal(Ω/F) →* W where
  toFun σ := (h σ).choose
  map_one' := by
    symm
    apply (h 1).choose_spec.2
    intro a
    rw [map_one]
    rfl
  map_mul' σ δ := by
    symm
    apply (h (σ * δ)).choose_spec.2
    intro a
    change σ (δ (x a)) = _
    rw [(h δ).choose_spec.1 a, (h σ).choose_spec.1, map_mul]
    rfl

theorem monodromy_spec (h : HasFreeOrbit F ρ x) (σ : Gal(Ω/F)) (a : A) :
    σ (x a) = x (ρ (monodromy F ρ x h σ) a) :=
  (h σ).choose_spec.1 a

theorem mem_ker_monodromy_iff (h : HasFreeOrbit F ρ x) (σ : Gal(Ω/F)) :
    σ ∈ (monodromy F ρ x h).ker ↔ ∀ a : A, σ (x a) = x a := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro hσ a
    rw [monodromy_spec F ρ x h σ a, hσ, map_one]
    rfl
  · intro hσ
    symm
    apply (h σ).choose_spec.2
    intro a
    rw [map_one]
    exact hσ a

end Orbit

section Conductor

variable {W : Type t} [Group W] {Γ : Type u} [Group Γ]
  {K : Type w} [Field K] {V : Type s} [AddCommGroup V] [Module K V]
  (τ : W →* (V ≃ₗ[K] V))

/-- The fixed space for a subgroup of the Weyl group acting linearly. -/
def fixedSpace (H : Subgroup W) : Submodule K V where
  carrier := {v | ∀ w ∈ H, τ w v = v}
  add_mem' ha hb w hw := by rw [map_add, ha w hw, hb w hw]
  zero_mem' w _ := map_zero _
  smul_mem' c _ ha w hw := by rw [map_smul, ha w hw]

/-- Rank defect of the full image, used on the finite-dimensional toral Lie algebra. -/
def conductor (π : Γ →* W) : ℕ :=
  Module.finrank K V - Module.finrank K (fixedSpace τ π.range)

/-- Rank defect for a single element as in §5.7. -/
def generatorConductor (w : W) : ℕ :=
  Module.finrank K V - Module.finrank K (LinearMap.fixedSubmodule (τ w).toLinearMap)

end Conductor

/-- Continuity for a finite target, invariance under change of geometric point,
and the cyclic generator form of the conductor. -/
def MonodromyConductorStatement : Prop :=
  ∀ (F : Type u) [Field F] (Ω : Type v) [Field Ω] [Algebra F Ω] [Algebra.IsIntegral F Ω]
    (K : Type w) [Field K] [Algebra K Ω] (A : Type z) [CommRing A] [Algebra K A]
    (W : Type t) [Group W] [Finite W] (ρ : W →* (A →ₐ[K] A))
    (x : A →ₐ[K] Ω) (h : HasFreeOrbit F ρ x)
    (V : Type s) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (τ : W →* (V ≃ₗ[K] V)),
    let π := monodromy F ρ x h
    IsOpen (π.ker : Set Gal(Ω/F)) ∧
    (∀ g : W, ∃ hg : HasFreeOrbit F ρ (x.comp (ρ g)),
      let π' := monodromy F ρ (x.comp (ρ g)) hg
      (∀ σ : Gal(Ω/F), π' σ = g⁻¹ * π σ * g) ∧ conductor τ π' = conductor τ π) ∧
    (∀ w : W, Subgroup.zpowers w = π.range →
      fixedSpace τ π.range = LinearMap.fixedSubmodule (τ w).toLinearMap ∧
      conductor τ π = generatorConductor τ w)

end Langlands.Ngo.Local
