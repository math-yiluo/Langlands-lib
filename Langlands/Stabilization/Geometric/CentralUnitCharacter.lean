import Langlands.Stabilization.Geometric.CentralTranslates
import Langlands.Stabilization.Geometric.Descent.CentralUnits

noncomputable section

open Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

open Descent

/-- The product over `S` of an automorphic central character trivial on
bounded elements outside `S` kills the rational central units. -/
def CentralUnitCharacterStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    (Z : GlobalCentralTorus G) (ζ : Z.Character) {S : Finset (Place F)},
    ζ.TrivialOnBoundedOutside S → (∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) →
    ∀ (i : G.Index) {K : Levels (G.component i).G}, HyperspecialOutside S K →
    ∀ z ∈ centralUnits S (Z.embed i) K, ζ.onPlaces S (Z.rationalAt S z) = 1

end Langlands.Stabilization.Geometric
