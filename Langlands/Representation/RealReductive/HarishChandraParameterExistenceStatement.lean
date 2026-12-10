import Langlands.Algebra.HarishChandra.ParabolicIndependenceStatement
import Langlands.Representation.RealReductive.InducedInfinitesimalCharacterStatement

/-! # Every central character has a Harish-Chandra parameter

For a finite-dimensional complex Lie algebra `𝔤` with a split Cartan subalgebra `𝔥`, every
algebra character `χ` of the center `Z(𝔤)` of the universal enveloping algebra is the central
character attached to some linear form `Λ` on `𝔥` by the Harish-Chandra shift
(Knapp 1986, Proposition 8.21). -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open Langlands.Algebra.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

/-- Every algebra character of the center of `U(𝔤)` has a Harish-Chandra parameter on a split
Cartan subalgebra `𝔥` of a finite-dimensional complex Lie algebra `𝔤`: there is `Λ ∈ 𝔥^*` with
`IsHarishChandraParameter 𝔥 Λ χ`. Knapp 1986, Proposition 8.21, printed p. 224, with the
Harish-Chandra isomorphism of Theorems 8.18 and 8.19. -/
def HarishChandraParameterExistenceStatement : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] (H : LieSubalgebra ℂ L),
    IsSplitCartan H →
    ∀ χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →ₐ[ℂ] ℂ,
      ∃ Λ : H →ₗ[ℂ] ℂ, IsHarishChandraParameter H Λ χ

end Langlands.RealReductive
