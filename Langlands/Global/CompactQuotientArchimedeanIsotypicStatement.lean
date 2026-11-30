import Langlands.Global.AdelicRestrictionSplitCentreCanonical
import Langlands.Global.AdelicGroupProduct
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.Representation.Unitary.DiscretePart

/-! # An irreducible summand of `L²([G])` is isotypic at the archimedean place

Let `G` be a connected reductive group over a number field `F` whose canonical quotient
`[G] = A_G G(F) \ G(𝔸_F)` is compact, and let `T₀` be an irreducible closed
`G(𝔸_F)`-invariant subspace of `L²([G])`. The proposition
`CompactQuotientArchimedeanIsotypicStatement` asserts that any two irreducible closed
`G(F_∞)`-invariant subspaces of `T₀` are unitarily equivalent as representations of `G(F_∞)`.

It follows from the factorization `T₀ ≅ π_∞ ⊗̂ π_f` of an irreducible unitary representation of
`G(𝔸_F) = G(F_∞) × G(𝔸_{F,f})` (Getz–Hahn 2024, Theorem 6.6.1, which rests on the type I property
of `G(F_∞)`, their Theorem 3.10.2, and on Folland 2015, Theorem 7.17): restricted to `G(F_∞)`,
`T₀` is a multiple of the irreducible representation `π_∞`. The paired Markdown gives the
argument. The module states the proposition and contains no proof. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.RestrictionSplitCentre

open Langlands.GroupScheme AdelicGroupPoints

/-- **An irreducible summand of `L²([G])` is isotypic at the archimedean place.** Let `F` be a
number field and `G` an affine group scheme over `F`, locally of finite type and connected
reductive, whose canonical quotient `[G] = A_G G(F) \ G(𝔸_F)` is compact. Let `T₀` be a nonzero
closed `G(𝔸_F)`-invariant subspace of `L²([G])` (canonical measure, right regular
representation) without closed invariant subspaces other than `0` and `T₀`. Let `W₁` and `W₂` be
closed subspaces of `T₀`, each nonzero, invariant under the right translations by the points of
`G(F_∞)` (included in `G(𝔸_F)` with finite component `1`) and without closed invariant subspaces
for these translations other than `0` and itself. Then there is a linear isometric equivalence
`u` from `W₁` onto `W₂` intertwining the actions of `G(F_∞)`: `u y = g · u x` whenever
`y = g · x`. -/
def CompactQuotientArchimedeanIsotypicStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G),
    CompactSpace (CanonicalQuotient F G) →
    ∀ T₀ W₁ W₂ : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G)),
      Langlands.Analysis.IsIrreducibleSubrepresentation
        (canonicalL2RightAction F G centralSplitTorusCharacter hG) T₀ →
      W₁ ≤ T₀ → W₂ ≤ T₀ →
      Langlands.Analysis.IsIrreducibleSubrepresentation
        ((canonicalL2RightAction F G centralSplitTorusCharacter hG).comp
          (ofInfinite F G).toMonoidHom) W₁ →
      Langlands.Analysis.IsIrreducibleSubrepresentation
        ((canonicalL2RightAction F G centralSplitTorusCharacter hG).comp
          (ofInfinite F G).toMonoidHom) W₂ →
      ∃ u : W₁ ≃ₗᵢ[ℂ] W₂, ∀ (g : InfiniteAdelicGroupPoints F G) (x y : W₁),
        (y : Lp ℂ 2 (canonicalMeasure F G)) =
          canonicalL2RightAction F G centralSplitTorusCharacter hG (ofInfinite F G g) x →
        (u y : Lp ℂ 2 (canonicalMeasure F G)) =
          canonicalL2RightAction F G centralSplitTorusCharacter hG (ofInfinite F G g) (u x)

end Langlands.Global.RestrictionSplitCentre
