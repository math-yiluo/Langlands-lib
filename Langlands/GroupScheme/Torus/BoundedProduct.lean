import Langlands.GroupScheme.Torus.AffineDiagonalizableTranslation

/-! # Boundedness of a product of torus translations -/

universe u v
open CategoryTheory

namespace Langlands.GroupScheme.CharacterAction

/-- For a finite family of `n` characters, if each translate by an `n`-th
power is bounded, the translate by the product is bounded. Here the
subring of bounded values must be closed under taking `n`-th roots. -/
def BoundedProductStatement : Prop :=
  ∀ {R : CommRingCat.{u}} {M : Type u} [AddCommGroup M]
    {A C : CommAlgCat.{u} R} (a : Action (M := M) A) (B : Subring C)
    {I : Type v} [Fintype I],
    (∀ z : C, z ^ Fintype.card I ∈ B → z ∈ B) →
    ∀ (g : A ⟶ C) (t : I → Multiplicative M →* Cˣ),
      (∀ i (z : A), (a.act (t i ^ Fintype.card I) g).hom z ∈ B) →
      ∀ z : A, (a.act (∏ i, t i) g).hom z ∈ B

end Langlands.GroupScheme.CharacterAction
