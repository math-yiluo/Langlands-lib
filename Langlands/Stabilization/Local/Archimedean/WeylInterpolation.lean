import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Interpolation of finitely many induced characters (MW IX.5.6)

A spectral label `x : X` has parameter `coord x` in an ambient complex vector space.
The analytic and growth conditions on the families are encoded by a submodule stable under
the Weyl action and multiplication by linear forms of the parameter. -/

noncomputable section

open Classical Finset

namespace Langlands.Stabilization.Local.Archimedean

universe u v w t r i

/-- A finite exceptional arrangement in the twist parameter space. Each member is proper
and invariant by all translations from the central subspace `Z`. -/
def CentralArrangement {V : Type v} [AddCommGroup V] [Module ℂ V] (Z : Submodule ℂ V)
    (H : Finset (AffineSubspace ℂ V)) : Prop :=
  ∀ S ∈ H, S ≠ ⊤ ∧ ∀ z ∈ S, ∀ a ∈ Z, z + a ∈ S

/-- The Weyl average normalized by the subgroup order in IX.5.6 (4). The input to this
average includes the polynomial multiplier. -/
def leviAverage {W : Type w} [Group W] [Fintype W] (U : Subgroup W)
    {X : Type t} [MulAction W X] (f : X → ℂ) (x : X) : ℂ :=
  (↑(Fintype.card U) : ℂ)⁻¹ * ∑ g : W, f (g • x)

/-- Interpolation outside a central arrangement. The points `s j z` have spectral parameters
`μ j + e z`. The input family `f` is invariant under the Levi Weyl subgroup `U`. The full
invariant families in the submodule `B` are realizable by `pw`. -/
def WeylInterpolationStatement : Prop :=
  ∀ {E : Type u} [AddCommGroup E] [Module ℂ E] {V : Type v} [AddCommGroup V] [Module ℂ V]
    {W : Type w} [Group W] [Fintype W] [DistribMulAction W E] [SMulCommClass W ℂ E]
    (U : Subgroup W) (e : V →ₗ[ℂ] E) (Z : Submodule ℂ V),
    (∀ g : W, g ∉ U → ∃ z, g • e z ≠ e z) → (∀ a ∈ Z, ∀ g : W, g • e a = e a) →
    ∀ {X : Type t} [MulAction W X] (coord : X → E), (∀ g : W, ∀ x, coord (g • x) = g • coord x) →
    ∀ {J : Type i} [Fintype J] (μ : J → E) (s : J → V → X),
    (∀ j z, coord (s j z) = μ j + e z) →
    ∃ H : Finset (AffineSubspace ℂ V), CentralArrangement Z H ∧
      ∀ z : V, (∀ S ∈ H, z ∉ S) →
      ∀ (B : Submodule ℂ (X → ℂ)),
        (∀ f ∈ B, ∀ g : W, (fun x => f (g • x)) ∈ B) →
        (∀ f ∈ B, ∀ l : E →ₗ[ℂ] ℂ, (fun x => l (coord x) * f x) ∈ B) →
        ∀ {G : Type r} (pw : G → X → ℂ),
          (∀ h ∈ B, (∀ g : W, ∀ x, h (g • x) = h x) → ∃ a, pw a = h) →
          ∀ f ∈ B, (∀ g ∈ U, ∀ x, f (g • x) = f x) →
            ∃ h ∈ B, ∃ a, pw a = leviAverage U h ∧ ∀ j, pw a (s j z) = f (s j z)

end Langlands.Stabilization.Local.Archimedean
