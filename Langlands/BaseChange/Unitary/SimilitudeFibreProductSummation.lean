import Langlands.BaseChange.Unitary.SimilitudeFiniteFibreParametrization
import Langlands.TraceFormula.TwistedOrbitHomeomorph

/-! From orbital products to stable orbital sums. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory MeasureTheory Filter
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme Langlands.TraceFormula
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

local notation "V[" k "]" => Langlands.Global.FinitePlace k
local notation "X[" k ", " G "]" => normOneSubgroup k G
local notation "Gv[" k ", " G ", " v "]" => PlaceGroupPoints k G (Sum.inr v)

/-- On a fibre with a finite product parametrization and closed orbits, invariant
orbital integrals of a centrally averaged tensor test give a stable sum. Any
pointwise factorization on the specified representatives sums to a product. -/
def SimilitudeFibreProductSummation : Prop :=
  ∀ (k : Type) [Field k] [NumberField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {S : Finset V[k]} (U : SimilitudeTensorLevel k G S) (f : SimilitudeTensorTest k G U)
    (i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) (d : SimilitudeTraceNormalization k G i)
    (θ : X[k, G] ≃ₜ* X[k, G]) (σ : ∀ v, Gv[k, G, v] →* Gv[k, G, v])
    (p : X[k, G] → Prop) (P : ∀ v, Gv[k, G, v] → Prop) (x : X[k, G]),
    SimilitudeFibreProduct U θ.toMonoidHom σ p P x →
    (∀ y z, p y → IsTwistedConjugate ⊤ θ.toMonoidHom y z → p z) →
    (∀ y, p y → IsClosed (TwistedOrbit θ y)) →
    ∀ (b : ∀ v, SimilitudeFibreRepresentatives (σ v) (P v))
      (m : SimilitudeLocalOrbitalMeasures θ.toMonoidHom Measure.haar),
    let F := similitudeCentralAverage k G i d f.global
    (∀ y z, p y → p z → IsTwistedConjugate ⊤ θ.toMonoidHom y z → m.value F y = m.value F z) →
    (∃ a : SimilitudeStableOrbitalSum θ.toMonoidHom Measure.haar F p, a.measures = m) ∧
    ∀ᶠ R : Finset V[k] in atTop,
      ∀ (a : SimilitudeStableOrbitalSum θ.toMonoidHom Measure.haar F p), a.measures = m →
      ∀ (C : ℂ) (L : ∀ v, Gv[k, G, v] → ℂ),
      (∀ y, p y → infinite k G y = infinite k G x →
        (∀ v ∉ R, atPlace k G (.inr v) y = atPlace k G (.inr v) x) →
        m.value F y = C * ∏ v ∈ R, L v (atPlace k G (.inr v) y)) →
      a.value = C * ∏ v ∈ R, ∑ s, L v ((b v).point s)

end Langlands.BaseChange.Unitary
