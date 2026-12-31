import Langlands.Endoscopy.MW.KStable
import Langlands.Endoscopy.SimultaneousTransfer.Auxiliary

/-! # Stable conjugacy of strongly regular elements -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric
namespace Langlands.Endoscopy.MW
open SimultaneousTransfer
universe u

/-- For a strongly regular rational point the entire geometric stabilizer lies in
`I`, and geometric conjugacy coincides with the (st1) criterion. -/
def RegularStableStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))},
    IsConnectedReductive G → ∀ (θ : G ≅ G), FiniteGeometricOuterOrder θ →
    ∀ p, Nonempty (RegularModel θ p) →
      (∀ g : GeometricPoints G, g ∈ stableCentralizer θ (G.constantPoint p _) ↔
        twistedAction θ g (G.constantPoint p _) = G.constantPoint p _) ∧
      ∀ q, StableInChart θ p q ↔ geometricConjugate θ p q

end Langlands.Endoscopy.MW
