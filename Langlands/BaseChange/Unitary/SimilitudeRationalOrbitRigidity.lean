import Langlands.BaseChange.Unitary.SimilitudeGlobalTests
import Langlands.TraceFormula.AdelicLocalTwistTransport

/-! Rigidity of single-place changes of rational orbits outside a fixed place. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

open AlgebraicGeometry CategoryTheory Filter
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary


local notation "σ[" G ", " k ", " τ ", " v "]" => (G).affinePointsTarget (τ : Aut G).asIso.hom (placeCompletion k v)

/-- Fix one exceptional place and a compact set of allowed representatives there.
At almost every other finite place, a rational orbit agreeing with the reference
orbit elsewhere can meet the level only in the reference local class. -/
def SimilitudeRationalOrbitRigidity : Prop :=
  ∀ (k : Type) [Field k] [NumberField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {S : Finset (Langlands.Global.FinitePlace k)} (U : SimilitudeTensorLevel k G S)
    (i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G),
    SimilitudeTraceNormalization k G i → ∀ τ : Aut G,
    (∀ a, adelicAut k τ (positivePointMap k G _ i a) = positivePointMap k G _ i a) →
    ∀ (x : AdelicGroupPoints k G) (w : Place k) (K : Set (PlaceGroupPoints k G w)),
    IsCompact K → ∀ᶠ v : Langlands.Global.FinitePlace k in cofinite,
    ∀ r : RationalGroupPoints k G,
      (∃ z ∈ K, IsTwistedConjugate ⊤ (σ[G, k, τ, w]) (atPlace k G w (rational k G r)) z) →
      (∃ z ∈ U.level v, IsTwistedConjugate ⊤ (σ[G, k, τ, .inr v])
        (atPlace k G (.inr v) (rational k G r)) z) →
      (∀ u : Place k, u ≠ w → u ≠ .inr v → IsTwistedConjugate ⊤ (σ[G, k, τ, u])
        (atPlace k G u (rational k G r)) (atPlace k G u x)) →
      IsTwistedConjugate ⊤ (σ[G, k, τ, .inr v]) (atPlace k G (.inr v) (rational k G r))
        (atPlace k G (.inr v) x)

end Langlands.BaseChange.Unitary
