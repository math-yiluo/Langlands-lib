import Langlands.Stabilization.Local.Weighted.CoverProjectionStatement

/-! # Measured generators under the forward transpose at a central covering -/

noncomputable section
open Classical MeasureTheory
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer QuotientIntegration HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace twistedPointTotallyDisconnected

namespace CentralCoverChart

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G S : SourceSpace F}

/-- A subgroup of the stabilizer, with Haar and quotient measures and
absolute convergence of the ordinary orbital integrals. -/
structure MeasuredOrbit (X : SourceSpace F) (a : rationalPoints X.G) where
  H : Subgroup (rationalPoints X.G)
  le : H ≤ (rationalTwist X.α).centralizer a
  m : OrbitMeasure X.D.dg H
  integrable : ∀ f : SchwartzBruhat (rationalPoints X.G),
    Integrable (f.val ∘ cosetOrbit (rationalTwist X.α) a le) m.ν

def MeasuredOrbit.value {a : rationalPoints G.G} (A : MeasuredOrbit G a)
    (f : SchwartzBruhat (rationalPoints G.G)) : ℂ :=
  ∫ q, weightedOrbit (rationalTwist G.α) a A.le G.D.ω f q ∂A.m.ν

/-- The quotient measure upstairs induces the restriction to each piece
by the indicated right translate of the covering map. -/
def OrbitTransport (C : CentralCoverChart G S) {a : rationalPoints S.G}
    (A : MeasuredOrbit S a) (B : MeasuredOrbit G (C.proj a)) (u : rationalPoints G.G) : Prop :=
  ∃ e : LeftQuotient A.H → LeftQuotient B.H,
    MeasurePreserving e A.m.ν (B.m.ν.restrict (C.sheet B.H u)) ∧
    ∀ x, e (leftQuotientMap A.H x) = leftQuotientMap B.H (C.proj x * u)

end CentralCoverChart
open CentralCoverChart

/-- The change of orbital measure in III.3.2–3, including singular orbits,
with the double-class factor for the specified quotient measures. -/
def CoverGeneratorLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G S : SourceSpace F}
    (C : CentralCoverChart G S) (U : Finset (rationalPoints G.G)), C.Representatives U →
    C.fullImage.Normal → (∀ y ∈ C.upstairs, ∀ x, x⁻¹ * y * x ∈ C.upstairs) →
    ∀ a ∈ C.upstairs, ∀ (A : MeasuredOrbit S a) (B : MeasuredOrbit G (C.proj a)),
    C.Z ≤ B.H → (∀ u ∈ U, C.OrbitTransport A B u) →
    (∀ (f : coverTests C.downstairs) (φ : coverTests C.upstairs),
      (∀ x, φ.val x = C.average U f.val x) →
      A.value φ.val = (C.doubleCount B.H : ℂ)⁻¹ * B.value f.val) ∧
    (HasCuts G C.downstairs → ∀ (T : C.Passage) (δ : geomIn S C.upstairs)
      (ε : geomIn G C.downstairs) (c : ℂ),
      (∀ f : coverTests C.upstairs, δ.val (S.tests.classOf f.val) = c * A.value f.val) →
      (∀ f : coverTests C.downstairs, ε.val (G.tests.classOf f.val) = c * B.value f.val) →
      C.includeImage (T.forward δ) = (C.doubleCount B.H : ℂ)⁻¹ • ε)

#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.MeasuredOrbit
#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.MeasuredOrbit.value
#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.OrbitTransport
#check Langlands.Stabilization.Local.Weighted.CoverGeneratorLaws
end Langlands.Stabilization.Local.Weighted
