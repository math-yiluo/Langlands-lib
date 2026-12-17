import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! # A separated open stable under automorphisms -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

universe u

/-- Remove the closure of the first projection of the points added in closing
up the relative diagonal. -/
noncomputable def stableSeparatedOpen {X S : Scheme.{u}} (f : X ⟶ S) : X.Opens :=
  let D := Set.range (pullback.diagonal f)
  ⟨(closure ((pullback.fst f f) '' (closure D \ D)))ᶜ, isClosed_closure.isOpen_compl⟩

/-- The separated open is dense for quasi-compact source and commutes with
universally open base change, including isomorphisms of schemes over the base. -/
def StableSeparatedOpenStatement : Prop :=
  ∀ (X S : Scheme.{u}) (f : X ⟶ S),
    IsSeparated ((stableSeparatedOpen f).ι ≫ f) ∧
    (CompactSpace X → Dense (stableSeparatedOpen f : Set X)) ∧
    ∀ (Y T : Scheme.{u}) (p : Y ⟶ X) (h : Y ⟶ T) (g : T ⟶ S) [UniversallyOpen g],
      IsPullback p h f g → stableSeparatedOpen h = p ⁻¹ᵁ stableSeparatedOpen f

end Langlands.AlgebraicGeometry
