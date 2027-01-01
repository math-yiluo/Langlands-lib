import Langlands.Stabilization.TwistedElliptic.MWParameters
import Langlands.Stabilization.TwistedElliptic.CentralWeylReduction

/-! # The signed root test in the framed parameter space -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.PrenormParameters

open GroupScheme TwistedElliptic

set_option autoImplicit false

/-- Absolute roots with their descended orbit sums index the signed test.
At every torus parameter the reflections it selects generate exactly the Weyl
subgroup induced by the neutral twisted centralizer. -/
def ParameterRootsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F} (A : MW.Frame L),
    Finite A.T.OrbitRoot ∧
    (∀ a : A.T.OrbitRoot, ∃ w ∈ A.T.weyl, A.T.Reflects a.endoPair w) ∧
    (∀ (a : A.T.OrbitRoot) (z : A.T.Points), A.T.incl z ∈ Subgroup.center (Geom L.group) →
      GeometricRoot.value a.normRoot (A.T.conorm z) = 1) ∧
    ∀ (q : Geom L.group) (m : A.T.Target), A.T.Represents q m →
      A.localWeyl q = Subgroup.closure (A.T.signedReflections m)

end Langlands.Stabilization.Descent.PrenormParameters
