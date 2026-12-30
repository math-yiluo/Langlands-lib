import Langlands.Stabilization.Local.WeightedPadic.DescentGeometry

/-! # Composing rational twisted Levi charts at an Iwasawa compact subgroup -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

/-- A compact open subgroup giving the Iwasawa product for all charts from the small
Levi can be used for a measured composite chart, with the exact radical product. -/
def CompositeSourceLeviStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M N : SourceSpace F}
    (L : SourceLevi X M) (Q : SourceLevi M N) (K : Subgroup (rationalPoints X.G)),
    IsCompact (K : Set (rationalPoints X.G)) → IsOpen (K : Set (rationalPoints X.G)) →
    (∀ (J : LeviCoordinates X.α N.α) (g : rationalPoints X.G),
      ∃ (m : rationalPoints N.G) (u : J.chart.U) (k : K), g = J.chart.i m * u.val * k.val) →
    ∃ P : SourceLevi X N, SameComposite P L Q ∧ RadicalProduct P L Q ∧ P.L.chart.K = K

#check CompositeSourceLeviStatement

end Langlands.Stabilization.Local.WeightedPadic
