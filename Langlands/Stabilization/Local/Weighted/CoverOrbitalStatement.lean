import Langlands.Stabilization.Local.Weighted.CoverFibersStatement

/-! # The two regular orbital integral formulas at a central covering -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer QuotientIntegration HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace twistedPointTotallyDisconnected

namespace CentralCoverChart

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G S : SourceSpace F} (C : CentralCoverChart G S)

/-- The rational points of the neutral centralizer at the regular point. -/
abbrev torus (X : SourceSpace F) (p : Regular X.α) := neutralPoints (X.D.model p).i

/-- The rational quotient map given on representatives by `j` transports the
chosen quotient measure to its restriction to the indicated clopen piece. -/
def Transport (p : Regular G.α) (a : Regular S.α) (u : rationalPoints G.G)
    (j : rationalPoints S.G → rationalPoints G.G) : Prop :=
  ∃ e : LeftQuotient (torus S a) → LeftQuotient (torus G p),
    MeasurePreserving e (S.D.neutral a).ν ((G.D.neutral p).ν.restrict (C.sheet (torus G p) u)) ∧
    ∀ x, e (leftQuotientMap (torus S a) x) = leftQuotientMap (torus G p) (j x)

/-- Evaluation of an almost compact test at a regular orbit by its height slice. -/
def acValue (X : SourceSpace F) (p : Regular X.α) (f : (twistedHeight X.α).ac) : ℂ :=
  X.D.normalized X.d p ((twistedHeight X.α).slice ((twistedHeight X.α).height p.val) f)

end CentralCoverChart

open CentralCoverChart

/-- MW III.3.1, lemma (i) and (ii), with the geometric and measure comparisons
specified at the regular points involved in each formula. -/
def CoverOrbitalLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G S : SourceSpace F}
    (C : CentralCoverChart G S) (U : Finset (rationalPoints G.G)), C.Representatives U →
    C.fullImage.Normal → (∀ y ∈ C.upstairs, ∀ x, x⁻¹ * y * x ∈ C.upstairs) →
    ∀ (p : Regular G.α) (a : Regular S.α), C.Z ≤ torus G p → a.val ∈ C.upstairs →
    (p.val = C.proj a.val →
      sqrtDiscriminant S.α a.val = sqrtDiscriminant G.α p.val →
      (∀ u ∈ U, C.Transport p a u (fun x => C.proj x * u)) →
      ∀ (f : coverTests C.downstairs) (φ : coverTests C.upstairs),
        (∀ x, φ.val x = C.average U f.val x) →
        (C.doubleCount (torus G p) : ℂ)⁻¹ * G.D.normalized G.d p f.val =
          S.D.normalized S.d a φ.val) ∧
    (∀ (z : C.Z) (b : rationalPoints G.G → Regular S.α), p.val = z.val * C.proj a.val →
      (∀ u ∈ U, (b u).val ∈ C.upstairs ∧
        C.proj (b u).val = u⁻¹ * C.proj a.val * u ∧
        sqrtDiscriminant S.α (b u).val = sqrtDiscriminant G.α p.val ∧
        C.Transport p (b u) u (fun x => u * C.proj x)) →
      ∀ (φ : coverTests C.upstairs) (f : (twistedHeight G.α).ac),
        (∀ w : C.Z, ∀ x ∈ C.upstairs, f.val (w.val * C.proj x) = φ.val x) →
        (C.doubleCount (torus G p) : ℂ) * (U.card : ℂ)⁻¹ *
          (∑ u ∈ U, (G.D.ω u : ℂ) * S.D.normalized S.d (b u) φ.val) = acValue G p f)

#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.Transport
#check Langlands.Stabilization.Local.Weighted.CoverOrbitalLaws

end Langlands.Stabilization.Local.Weighted
