import Langlands.Stabilization.Local.Weighted.CoverSheetsStatement

/-! # Comparing weighted orbital densities on the covering sheets -/

noncomputable section
open Classical MeasureTheory
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace CentralCoverChart

/-- The star integrals use a common measured quotient, possibly presented
by different stabilizers. The maps to the ambient sheets are induced by
`x ↦ q(x)i(u)` and those to the common domain by the identity on the star group. -/
def CommonSheets {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G S M : SourceSpace F}
    (C : CentralCoverChart G S) (L : SourceLevi G M) (U : Finset (rationalPoints M.G))
    (T : Subgroup (rationalPoints G.G)) (dg : Measure (LeftQuotient T))
    (P : rationalPoints M.G → Subgroup (rationalPoints S.G))
    (ds : ∀ u, Measure (LeftQuotient (P u))) : Prop :=
  ∃ (H : Subgroup (rationalPoints S.G)) (dh : Measure (LeftQuotient H)), ∀ u ∈ U,
    C.SheetMeasures H T dh dg (L.L.chart.i u) ∧
    ∃ e : LeftQuotient (P u) → LeftQuotient H, MeasurePreserving e (ds u) dh ∧
      ∀ x, e (leftQuotientMap (P u) x) = leftQuotientMap H x

end CentralCoverChart

/-- MW III.3.3 at the level of the weighted densities. The factors `c` and `b`
allow for the square roots of the discriminants of the semisimple parts. -/
def CoverDensityLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G S M N : SourceSpace F}
    (C : CentralCoverChart G S) (D : CentralCoverChart M N)
    (L : SourceLevi G M) (K : SourceLevi S N), C.LeviSquare D L K → C.fullImage.Normal →
    (∀ y ∈ C.upstairs, ∀ x, x⁻¹ * y * x ∈ C.upstairs) →
    ∀ (U : Finset (rationalPoints M.G)), D.Representatives U →
    ∀ (H : Subgroup (rationalPoints M.G)) (T : Subgroup (rationalPoints G.G))
      (P : rationalPoints M.G → Subgroup (rationalPoints S.G))
      (dg : Measure (LeftQuotient T)) (ds : ∀ u, Measure (LeftQuotient (P u))),
    D.Z ≤ H → T = H.map L.L.chart.i.toMonoidHom → C.CommonSheets L U T dg P ds →
    ∀ (p : rationalPoints G.G) (a : rationalPoints M.G → rationalPoints S.G)
      (hp : T ≤ (rationalTwist G.α).centralizer p)
      (ha : ∀ u, P u ≤ (rationalTwist S.α).centralizer (a u))
      (c : ℂ) (b : rationalPoints M.G → ℂ),
    (∀ u ∈ U, a u ∈ C.upstairs ∧ C.proj (a u) = p ∧ b u = c) →
    ∀ (f : rationalPoints G.G → ℂ) (φ : rationalPoints M.G → rationalPoints S.G → ℂ)
      (V : LeftQuotient T → ℝ) (W : ∀ u, LeftQuotient (P u) → ℝ),
    (∀ u ∈ U, ∀ y ∈ C.upstairs, φ u y = f ((L.L.chart.i u)⁻¹ * C.proj y * L.L.chart.i u)) →
    (∀ u ∈ U, ∀ x, W u (leftQuotientMap (P u) x) =
      V (leftQuotientMap T (C.proj x * L.L.chart.i u))) →
    Integrable (fun q => weightedOrbit (rationalTwist G.α) p hp 1 f q * (V q : ℂ)) dg →
    (D.doubleCount H : ℂ)⁻¹ *
      (c * ∫ q, weightedOrbit (rationalTwist G.α) p hp G.D.ω f q * (V q : ℂ) ∂dg) =
      (U.card : ℂ)⁻¹ * ∑ u ∈ U, (G.D.ω (L.L.chart.i u) : ℂ) *
        (b u * ∫ q, weightedOrbit (rationalTwist S.α) (a u) (ha u) S.D.ω (φ u) q *
          (W u q : ℂ) ∂ds u)

#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.CommonSheets
#check Langlands.Stabilization.Local.Weighted.CoverDensityLaws
end Langlands.Stabilization.Local.Weighted
