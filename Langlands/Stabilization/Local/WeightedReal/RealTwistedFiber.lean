import Langlands.Endoscopy.SimultaneousTransfer.AlgebraicOrbit

/-! # Finiteness in a fibre of real twisted conjugacy classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- A morphism reflecting infinitesimal twisted conjugacy has only finitely many
real twisted conjugacy classes above any one real twisted conjugacy class. -/
def RealTwistedFiberStatement
    {G H : GroupScheme (Spec (CommRingCat.of ℝ))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (τ : G ≅ G) (θ : H ≅ H) (j : G ⟶ H) (q : rationalPoints H) : Prop :=
  let i := rationalPoints.map j
  let O := fun p => Set.range fun g => (rationalTwist τ).conj g p
  let W := Set.range fun h => (rationalTwist θ).conj h q
  τ.hom ≫ j = j ≫ θ.hom →
  (∀ p, i p ∈ W →
    (LinearMap.range (LinearMap.id - adjointDifferential θ (i p))).comap
      (Lie.targetMapLinear j ℝ) ≤ LinearMap.range (LinearMap.id - adjointDifferential τ p)) →
  (O '' {p | i p ∈ W}).Finite

#check RealTwistedFiberStatement

end Langlands.Stabilization.Local.WeightedReal
