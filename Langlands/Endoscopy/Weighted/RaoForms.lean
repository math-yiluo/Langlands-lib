import Langlands.Endoscopy.Weighted.RaoCovariance
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! # The orbit polynomial from an invariant pairing -/

noncomputable section
open Classical MeasureTheory Langlands.LocalField

namespace Langlands.Endoscopy.Weighted.Unramified

universe t w z r

/-- The step of degree at least two is `range i`, the step of degree at
least zero is `𝔭` and the step of degree at least minus one is `U`.
The image condition on the bracket is needed at just one point. -/
def RaoFormsStatement : Prop :=
  ∀ {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [LocallyCompactSpace M]
    {Y : Type z} (C : TwistedSpace M Y) (Q : Subgroup M) (hQ : IsClosed (Q : Set M))
    {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {α : Type} [Fintype α] (O : Set (α → F)) (ξ : (α → F) → Y)
    {𝔤 : Type r} [LieRing 𝔤] [LieAlgebra F 𝔤] [FiniteDimensional F 𝔤]
    (β : LinearMap.BilinForm F 𝔤) (U 𝔭 : Submodule F 𝔤) (i : (α → F) →ₗ[F] 𝔤),
    β.IsSymm → β.Nondegenerate → β.lieInvariant 𝔤 → Function.Injective i →
    LinearMap.range i = β.orthogonal U → LinearMap.range i ≤ 𝔭 → 𝔭 ≤ U →
    (∀ a ∈ 𝔭, ∀ b ∈ U, ⁅a, b⁆ ∈ U) →
    ∀ x₀ ∈ O, (fun a => ⁅i x₀, a⁆) '' (U : Set 𝔤) = β.orthogonal 𝔭 →
    letI : LocallyCompactSpace Q := hQ.locallyCompactSpace
    (∀ q : Q, ∃ (A : 𝔤 ≃ₗ⁅F⁆ 𝔤) (S : 𝔭 ≃ₗ[F] 𝔭) (T : (α → F) ≃ₗ[F] (α → F)),
      (∀ a b, β (A a) (A b) = β a b) ∧ A '' (U : Set 𝔤) = U ∧
      (∀ a : 𝔭, (S a).val = A a.val) ∧ (∀ x, i (T x) = A (i x)) ∧
      (Measure.modularCharacter q : ℝ) =
        (residueNormalizedAbsoluteValue F (LinearMap.det S.toLinearMap))⁻¹ ∧
      T '' O = O ∧ (∀ x ∈ O, ξ (T x) = C.conj q.val (ξ x))) →
    ∃ P : MvPolynomial α F, MvPolynomial.eval x₀ P ≠ 0 ∧ (IsEmpty α → P = 1) ∧
      (∀ x, MvPolynomial.eval x P ≠ 0 ↔ ∀ a ∈ U, ⁅i x, a⁆ ∈ LinearMap.range i → a ∈ 𝔭) ∧
      RaoLinearAction C Q hQ O P ξ

end Langlands.Endoscopy.Weighted.Unramified
