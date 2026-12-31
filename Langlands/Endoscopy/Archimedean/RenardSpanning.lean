import Langlands.Endoscopy.Archimedean.PaleyWienerBasis
import Langlands.Endoscopy.Archimedean.PaleyWienerProjection
import Langlands.Endoscopy.Archimedean.CompactTransfer
import Langlands.Endoscopy.Archimedean.LiftTwist

/-! # Spanning the elliptic blocks by Renard distributions -/

noncomputable section
open scoped InnerProductSpace

namespace Langlands.Endoscopy.Archimedean.PW.Blocks

open CompactTransfer

universe x v i j u t p q

variable {X : Type x} {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {I : Type i} {D : Blocks X V}

/-- Realization of one infinitesimal block with vanishing proper Levi traces. -/
def Coordinates.RealizesBlocks (a : D.Coordinates I) (A : Tests.{u,t})
    (tr : V →ₗ[ℂ] (imaginary D.dim → (A.test →ₗ[ℂ] ℂ)))
    {P : Type p} (proper : P → (A.test →ₗ[ℂ] ℂ)) : Prop :=
  ∀ (x : X) (F : a.data.Space), F ∈ a.data.supported {i | a.label i = x} →
    ∃ (Ω : Finset A.Types) (f : A.test), A.HasTypes Ω f ∧ (∀ p, proper p f = 0) ∧
      ∀ i (z : imaginary D.dim), tr (a.basis i) z f = a.data.read F i z.val

/-- Injectivity on Renard coordinates and single-block realization imply
blockwise spanning and supply a second system of orthogonal coordinates. -/
def RenardSpanningStatement : Prop :=
  ∀ {X : Type x} {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {I : Type i} {J : Type j} (D : Blocks X V) (a : D.Coordinates I)
    (b : J → V) (label : J → X), (∀ j, b j ∈ D.subspace (label j)) →
    (∀ j, b j ≠ 0) → (∀ j k, j ≠ k → ⟪b j, b k⟫_ℂ = 0) →
    Set.Finite (Set.range fun j => ‖b j‖) →
    ∀ (A : Tests.{u,t}) (tr : V →ₗ[ℂ] (imaginary D.dim → (A.test →ₗ[ℂ] ℂ)))
      {P : Type p} (proper : P → (A.test →ₗ[ℂ] ℂ))
      {Q : Type q} [AddCommGroup Q] [Module ℂ Q] (proj : A.test →ₗ[ℂ] Q),
    a.RealizesBlocks A tr proper →
    (∀ f, proj f = 0 → ∀ i z, tr (a.basis i) z f = 0) →
    (∀ (Ω : Finset A.Types) (f : A.test), A.HasTypes Ω f → (∀ p, proper p f = 0) →
      (∀ j z, tr (b j) z f = 0) → proj f = 0) →
    (∀ x, Submodule.span ℂ (b '' {j | label j = x}) = D.subspace x) ∧
    ∃ c : D.Coordinates J, (∀ j, c.basis j = b j) ∧ c.label = label

end Langlands.Endoscopy.Archimedean.PW.Blocks
