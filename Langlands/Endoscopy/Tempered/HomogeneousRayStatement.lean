import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Homogeneous coordinates along a square dilation -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Filter

universe f y g j a

/-- The invariant fiber and frame change on a square ray are determined
by their undilated data and the degrees of the frame vectors. -/
def HomogeneousRayStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F]
    {G : Type g} [Group G]
    {Y : Type y} [NormedAddCommGroup Y] [NormedSpace F Y]
    [MulAction G Y] [SMulCommClass G F Y]
    {J : Type j} [Fintype J] {A : Type a} [Nonempty A] (X : A → Y)
    (s : Fˣ) (χ : Y → J → F) (c : J → F) (C : Y → (J → F) →L[F] Y) (k : J → ℕ),
    ‖(s : F)‖ < 1 → Continuous χ → (∀ (g : G) w, χ (g • w) = χ w) →
    (∀ (u : Fˣ) w z, χ w = χ z → χ (u • w) = χ (u • z)) →
    (∀ j, χ (X j) = c) → (∀ y, χ y = c → ∃ j, ∃ g : G, g⁻¹ • X j = y) →
    (∀ (g : G) w b, g • C w b = C (g • w) b) →
    (∀ (u : Fˣ) w b, C (u • w) b = C w (fun j => (u : F) ^ k j * b j)) →
    (∀ x, (∃ g : G, (s ^ 2) • (g • x) = x) → χ x = χ 0) ∧
    ∃ (b : ℕ → J → F) (L : ℕ → (J → F) ≃ₗ[F] (J → F)),
      Tendsto b atTop (𝓝 (χ 0)) ∧
      (∀ n j, χ ((s ^ 2) ^ n • X j) = b n) ∧
      (∀ n y, χ y = b n → ∃ j, ∃ g : G, (s ^ 2) ^ n • (g⁻¹ • X j) = y) ∧
      (∀ n w (g : G) v, g • C ((s ^ 2) ^ n • (g⁻¹ • w)) v = C w (L n v)) ∧
      (∀ V ∈ 𝓝 (0 : J → F), ∃ W ∈ 𝓝 (0 : J → F), ∀ᶠ n in atTop, L n '' W ⊆ V) ∧
      (∀ n, LinearEquiv.det (L n) = (s ^ (∑ j, 2 * k j)) ^ n)

end Langlands.Endoscopy.Tempered
