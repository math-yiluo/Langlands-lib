import Langlands.Representation.RealReductive.CasimirElement
import Langlands.Representation.RealReductive.InnerType

/-!
# Casimir forms, Casimir multipliers and the sets `K · exp(𝔭_r)`
-/

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory
open scoped ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

universe u v

/-- **A Casimir multiplier.** An even smooth function `h` on `ℝ` with support in `[-r, r]`,
`r ≥ 0`. Its Fourier–Laplace transform `ĥ(z) = ∫ h(x) e^{z x} dx` is even and entire, so
`ĥ(z) = H_h(z²)` with `H_h` entire (`CasimirMultiplier.transform`); the multiplier assigns to an
infinitesimal character `χ` the number `H_h(χ(Ω))`, `Ω` a Casimir element, and its radius is
`r`. -/
structure CasimirMultiplier where
  /-- The even test function `h` on `ℝ`. -/
  profile : ℝ → ℂ
  /-- The radius `r`. -/
  radius : ℝ
  radius_nonneg : 0 ≤ radius
  contDiff_profile : ContDiff ℝ ∞ profile
  profile_neg : ∀ x : ℝ, profile (-x) = profile x
  support_profile_subset : Function.support profile ⊆ Set.Icc (-radius) radius

namespace CasimirMultiplier

/-- **The transform `H_h`**: `H_h(w) = ∫ h(x) e^{√w x} dx`, for any square root `√w` of `w`
(the principal one is used; the integral does not depend on the choice since `h` is even). It
is the entire function with `H_h(z²) = ĥ(z)`. -/
def transform (α : CasimirMultiplier) (w : ℂ) : ℂ :=
  ∫ x : ℝ, α.profile x * Complex.exp (w ^ (1 / 2 : ℂ) * x)

end CasimirMultiplier

namespace RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- **An invariant form of Cartan type on `𝔤`**: a symmetric bilinear form `B` on `𝔤` that is
invariant under `Ad(G)`, negative definite on `𝔨` and positive definite on `𝔭`. Such a form is
nondegenerate (its signature is `(dim 𝔭, dim 𝔨)`); `𝔨` and `𝔭` need not be orthogonal for it.
Compare Knapp 2002, §VII.2, whose form `B` of the reductive data `(G, K, θ, B)` is moreover
`θ`-invariant, which makes `𝔨` and `𝔭` orthogonal. -/
structure CasimirForm where
  /-- The bilinear form `B`. -/
  form : LinearMap.BilinForm ℝ R.lieAlgebra
  isSymm : form.IsSymm
  adjoint_invariant : ∀ (g : G) (X Y : R.lieAlgebra),
    form (R.adjoint g X) (R.adjoint g Y) = form X Y
  neg_of_mem_realKAlgebra : ∀ X ∈ R.realKAlgebra, X ≠ 0 → form X X < 0
  pos_of_mem_pSpace : ∀ X ∈ R.pSpace, X ≠ 0 → 0 < form X X

variable {R}

/-- **A basis adapted to `B`**: `B(Yₐ, Y_b) = sₐ δₐ_b` with signs `sₐ = ±1`. For such a basis,
`R.casimir Y s = ∑ₐ sₐ Yₐ²` is the Casimir element `Ω_B` of `B`. -/
def CasimirForm.IsAdaptedBasis (B : R.CasimirForm) {N : ℕ}
    (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) (s : Fin N → ℝ) : Prop :=
  (∀ a b, B.form (Y a) (Y b) = if a = b then s a else 0) ∧ ∀ a, s a * s a = 1

/-- **The bases of `R.casimir` are adapted to the invariant trace form.** Let `B` be a Casimir
form equal on `𝔤` to the form `β(X, Y) = Tr(L_{X Y}) + Tr(L_{Y† X†})` of `R.dagger`. A basis `Y`
of `𝔤` orthonormal for `R.lieTraceForm` with `Yₐ† = sₐ Yₐ` and `sₐ² = 1` is adapted to `B` with
the signs `s`: `B(Yₐ, Y_b) = sₐ δₐ_b`. So `R.casimir Y s` is the Casimir element of `B`. -/
theorem CasimirForm.isAdaptedBasis_of_lieTraceForm (B : R.CasimirForm)
    (hB : ∀ X Y : R.lieAlgebra, B.form X Y = involutionInvariantForm R.dagger (X : 𝔸) (Y : 𝔸))
    {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra}
    (hY : ∀ a b, R.lieTraceForm (Y a) (Y b) = if a = b then 1 else 0) {s : Fin N → ℝ}
    (hdag : ∀ a, R.dagger (Y a : 𝔸) = s a • (Y a : 𝔸)) (hs : ∀ a, s a * s a = 1) :
    B.IsAdaptedBasis Y s := by
  refine ⟨fun a b => ?_, hs⟩
  have h := hY a b
  simp only [lieTraceForm] at h
  rw [involutionTraceForm_eq_mul_invariantForm R.dagger (hs a) (hdag a)] at h
  rw [hB, ← one_mul (involutionInvariantForm R.dagger _ _), ← hs a, mul_assoc, h]
  split_ifs <;> simp

variable (R)

/-- **The set `K · exp(𝔭_r)`**: the elements `k exp(X)` with `k ∈ K`, `X ∈ 𝔭` and
`B(X, X) ≤ r²`. -/
def cartanTube (B : R.CasimirForm) (r : ℝ) : Set G :=
  {g | ∃ k ∈ R.maximalCompact, ∃ X ∈ R.pSpace, B.form X X ≤ r ^ 2 ∧ g = k * R.exp X}

end RealReductiveGroup

end Langlands.RealReductive
