import Langlands.AbelianScheme.Basic

/-! # Surjective homomorphisms of abelian varieties have quasi-sections -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- A surjective homomorphism of abelian varieties over a field has a section up to
isogeny. Let `k` be a field and `f : A ⟶ B` a homomorphism of abelian varieties over `k`
whose underlying morphism of schemes is surjective. Then there are a homomorphism
`g : B ⟶ A` and a positive integer `n` with `g ≫ f = n • 𝟙 B`, that is, `f ∘ g` is
multiplication by `n` on `B`. This is a consequence of Poincaré's complete reducibility
theorem over an arbitrary field (Conrad, *Chow's K/k-image and K/k-trace, and the
Lang–Néron theorem*, Corollary 3.20). -/
def SurjectiveHomQuasiSectionStatement : Prop :=
  ∀ (k : Type u) [Field k] (A B : AbelianScheme (Spec (.of k))) (f : A ⟶ B),
    Surjective (hom f) → ∃ (g : B ⟶ A) (n : ℕ), 0 < n ∧ g ≫ f = n • 𝟙 B

end Langlands.AbelianScheme
