import Langlands.BaseChange.Unitary.SimilitudeGlobalTests
import Langlands.TraceFormula.AdelicLocalTwistTransport

/-! Closedness of the adelic and local twisted orbits of rational points. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

/-- Compactness modulo positive scalars gives closed adelic and local orbits
for any twist fixing those scalars pointwise. -/
def SimilitudeRationalOrbitClosed : Prop :=
  ∀ (k : Type) [Field k] [NumberField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G),
    SimilitudeTraceNormalization k G i → ∀ τ : Aut G,
    (∀ a, adelicAut k τ (positivePointMap k G _ i a) = positivePointMap k G _ i a) →
    ∀ g : RationalGroupPoints k G,
    IsClosed (TwistedOrbit (adelicAut k τ) (rational k G g)) ∧
    ∀ v : Place k, IsClosed (Set.range fun x : PlaceGroupPoints k G v =>
      twistedConj (G.affinePointsTarget τ.asIso.hom (placeCompletion k v)) x
        (atPlace k G v (rational k G g)))

end Langlands.BaseChange.Unitary
