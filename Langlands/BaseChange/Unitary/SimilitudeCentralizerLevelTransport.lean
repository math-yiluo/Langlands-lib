import Langlands.BaseChange.Unitary.SimilitudeGlobalTests
import Langlands.TraceFormula.UnitTwistedOrbitalCoset

/-! # Almost everywhere preservation of centralizer levels -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Filter
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

/-- A coordinatewise topological isomorphism of twisted centralizers
preserves the tensor levels at almost all finite places, uniformly in the element. -/
def SimilitudeCentralizerLevelTransport : Prop :=
  ∀ (k : Type) [Field k] [NumberField k]
    (G H : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] [IsAffine H.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    {S : Finset (Langlands.Global.FinitePlace k)} (U : SimilitudeTensorLevel k G S)
    (W : SimilitudeTensorLevel k H S)
    (Θ : AdelicGroupPoints k G →* AdelicGroupPoints k G)
    (Ψ : AdelicGroupPoints k H →* AdelicGroupPoints k H)
    (θ : ∀ i, PlaceGroupPoints k G i →* PlaceGroupPoints k G i)
    (ψ : ∀ i, PlaceGroupPoints k H i →* PlaceGroupPoints k H i),
    Continuous Θ → Continuous Ψ →
    (∀ z i, atPlace k G i (Θ z) = θ i (atPlace k G i z)) →
    (∀ z i, atPlace k H i (Ψ z) = ψ i (atPlace k H i z)) →
    ∀ (x : AdelicGroupPoints k G) (y : AdelicGroupPoints k H)
      (e : twistedCentralizer Θ x ≃ₜ* twistedCentralizer Ψ y),
    (∀ (v : Langlands.Global.FinitePlace k) (a b : twistedCentralizer Θ x),
      atPlace k G (.inr v) a.val = atPlace k G (.inr v) b.val ↔
      atPlace k H (.inr v) (e a).val = atPlace k H (.inr v) (e b).val) →
    ∀ᶠ v in cofinite, ∀ a : twistedCentralizer Θ x,
      atPlace k G (.inr v) a.val ∈ U.level v ↔ atPlace k H (.inr v) (e a).val ∈ W.level v

end Langlands.BaseChange.Unitary
