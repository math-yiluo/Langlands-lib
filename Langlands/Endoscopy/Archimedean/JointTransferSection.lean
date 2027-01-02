import Langlands.Endoscopy.Archimedean.CompactTypeProjectors

/-! # A linear lift on the simultaneous image of transfer -/

noncomputable section
namespace Langlands.Endoscopy.Archimedean.CompactTransfer
open scoped Classical

universe u v p q a b

/-- A single algebraic section of the joint map works for all bounds on the
representatives of the stable classes. The domain imposes the simultaneous
image condition even when the individual transfers are surjective. -/
def LinearLifts {I : Type p} {D : Type q} (A : I → Tests.{u,v}) (Y : D → Target.{u,v})
    (T : ∀ d, Source A →ₗ[ℂ] (Y d).Stable) : Prop :=
  ∃ σ : LinearMap.range (LinearMap.pi T) →ₗ[ℂ] Source A,
    (∀ y, LinearMap.pi T (σ y) = y.val) ∧
    ∀ Ω : ∀ d, Finset (Y d).Types, ∃ Ω₀ : Finset (Types A),
      ∀ y : LinearMap.range (LinearMap.pi T), (∀ d, (Y d).Image (Ω d) (y.val d)) →
        HasTypes A Ω₀ (σ y)

/-- If the finite cuts descend to transfer and every bounded collection of
stable classes in its image is fixed by a common cut, the representatives can
be chosen linearly, independently of the bounds. -/
def JointTransferSectionStatement : Prop :=
  ∀ {I : Type p} {D : Type q} (A : I → Tests.{u,v}) (Y : D → Target.{u,v})
    (T : ∀ d, Source A →ₗ[ℂ] (Y d).Stable) (S : Spectrum.{a,b} (Source A))
    (π : TypeProjectors A S),
    (∀ s f g, (∀ d, T d f = T d g) → ∀ d, T d (π.apply s f) = T d (π.apply s g)) →
    (∀ Ω : ∀ d, Finset (Y d).Types, ∃ s : Finset S.Label, ∀ f,
      (∀ d, (Y d).Image (Ω d) (T d f)) → ∀ d, T d (π.apply s f) = T d f) →
    LinearLifts A Y T

end Langlands.Endoscopy.Archimedean.CompactTransfer
