import Langlands.BaseChange.Unitary.SimilitudeGlobalTests
import Langlands.TraceFormula.UnitTwistedOrbitalCoset

/-! Integral conjugators at almost all finite places of a closed adelic orbit. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Filter
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

/-- The levels contain all components of a compact set almost everywhere.
A closed adelic orbit satisfies the local coset condition almost everywhere. -/
def SimilitudeLevelCosets : Prop :=
  ∀ (k : Type) [Field k] [NumberField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {S : Finset (Langlands.Global.FinitePlace k)} (U : SimilitudeTensorLevel k G S),
    (∀ K : Set (AdelicGroupPoints k G), IsCompact K →
      ∀ᶠ v in cofinite, ∀ x ∈ K, atPlace k G (.inr v) x ∈ U.level v) ∧
    ∀ (τ : Aut G) (y : AdelicGroupPoints k G), IsClosed (TwistedOrbit (adelicAut k τ) y) →
      ∀ᶠ v in cofinite, atPlace k G (.inr v) y ∈ U.level v ∧
        IsTwistedCosetCondition (G.affinePointsTarget τ.asIso.hom (placeCompletion k (.inr v)))
          (atPlace k G (.inr v) y) (U.level v : Set _)

end Langlands.BaseChange.Unitary
