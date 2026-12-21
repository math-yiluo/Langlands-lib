import Langlands.Stabilization.Geometric.RelativePlaces
import Langlands.GroupScheme.Rational.CharactersStatement

/-! # Projection of relative heights for connected reductive groups -/

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global

universe u

namespace Langlands.Stabilization.Geometric

/-- Surjectivity of the relative map for a field extension and the resulting
kernel alternative at excluded finite places. -/
def RelativeHeightSurjectivity : Prop :=
  (∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    (M G : GroupScheme (Spec (CommRingCat.of F))) (i : M ⟶ G),
    IsConnectedReductive M → IsConnectedReductive G →
      Function.Surjective (projectRelative (algebraBaseMap F K) i)) ∧
  (∀ (F : Type u) [Field F] [NumberField F]
    (M G : GroupScheme (Spec (CommRingCat.of F))) (i : M ⟶ G),
    IsConnectedReductive M → IsConnectedReductive G →
    ∀ (V : Finset (Place F)) (v : Place F), v ∈ V → v.isRight →
      v ∉ geometricPlaces V i →
        ∃ x, x ≠ 0 ∧ projectRelative (algebraBaseMap F (AtPlace F v)) i x = 0)

end Langlands.Stabilization.Geometric
