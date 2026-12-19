import Langlands.GroupScheme.Rational.RelativeRoots

/-! # Negation stability of the relative roots of any split torus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- **Negation stability for split tori.** For every field `k`, connected reductive group
scheme `G` over `Spec k`, split torus `T` and homomorphism `i : T → G` (not necessarily a
monomorphism, and with image not necessarily a maximal split torus), the actual relative roots
of `T` through `i` are stable under negation: `α ∈ relativeRoots i → -α ∈ relativeRoots i`. -/
def SplitTorusRootNegationStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    (hG : IsConnectedReductive G) (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (_hT : IsSplitTorus T.toGrp) (i : T.toGrp ⟶ G),
    haveI := hG.isAffineHom
    ∀ α ∈ relativeRoots i, -α ∈ relativeRoots i

end Langlands.GroupScheme
