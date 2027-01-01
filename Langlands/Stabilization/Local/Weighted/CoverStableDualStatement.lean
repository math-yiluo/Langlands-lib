import Langlands.Stabilization.Local.Weighted.CoverStableQuotientStatement
import Langlands.Stabilization.Local.Weighted.CoverProjectionStatement

/-! # The two transposes on stable geometric distributions -/

noncomputable section
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

namespace CentralCoverChart

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (X : SourceSpace F) (V : Set (rationalPoints X.G))

/-- The clopen neighborhoods of `HasCuts` may be chosen to contain or miss
whole stable classes on the regular set. -/
def HasStableCuts : Prop :=
  ∀ O ⊆ V, FiniteOrbits (rationalTwist X.α) O →
    ∃ W : OrbitCut (rationalTwist X.α), O ⊆ W.carrier ∧ W.carrier ⊆ V ∧
      ∀ p q : Regular X.α, geometricConjugate X.α p.val q.val →
        (p.val ∈ W.carrier ↔ q.val ∈ W.carrier)

/-- Stable part of the distributions with finite orbit support in the given set. -/
def stableIn {X : SourceSpace F} (R : StableSource X) (U : Set (rationalPoints X.G)) :
    Submodule ℂ (geomIn X U) :=
  (stableDual X.tests (sourceRows X R)).comap (geomIn X U).subtype

end CentralCoverChart
open CentralCoverChart

/-- Local detection of stability and the dual maps of MW III.3.5. -/
def CoverStableDualLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F],
    (∀ {X : SourceSpace F} (R : StableSource X) (V : Set (rationalPoints X.G)),
      HasStableCuts X V → HasCuts X V ∧ ∀ δ : geomIn X V,
      (δ ∈ stableIn R V ↔ ∀ f : coverTests V, stableColumns R V f = 0 →
        δ.val (X.tests.classOf f.val) = 0) ∧
      (δ ∈ stableIn R V → ∀ d : almostGeom X, restrictGeom X d = ambient X V δ →
        ∀ f : acTests X V, stableACColumns R V f = 0 →
          d.val ((sourceChart X).almost.classOf f.val) = 0)) ∧
    ∀ {G S : SourceSpace F} (C : CentralCoverChart G S),
    C.RegularPassage → C.StableChart → (∃ U, C.Representatives U) →
    (∀ r : Regular G.α, r.val ∈ C.downstairs → torus G r = (rationalTwist G.α).centralizer r.val) →
    HasStableCuts G C.downstairs → HasStableCuts S C.upstairs →
    ∀ (R : StableSource G) (A : StableSource S) (T : C.Passage),
    (∀ a ∈ stableIn A C.upstairs, T.forward a ∈ stableIn R (C.proj '' C.upstairs)) ∧
    (∀ δ ∈ stableIn R C.downstairs, T.reverse δ ∈ stableIn A C.upstairs)

#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.HasStableCuts
#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.stableIn
#check Langlands.Stabilization.Local.Weighted.CoverStableDualLaws
end Langlands.Stabilization.Local.Weighted
