import Langlands.Stabilization.Local.Weighted.CoverLeviQuotientStatement

/-! # Quotient integration with the Levi multiplicity under a central covering -/

noncomputable section
open Classical MeasureTheory
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace CentralCoverChart

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G S : SourceSpace F} (C : CentralCoverChart G S)

/-- Measure comparison on each piece of the ambient quotient by a stabilizer. -/
def SheetMeasures (P : Subgroup (rationalPoints S.G)) (T : Subgroup (rationalPoints G.G))
    (ds : Measure (LeftQuotient P)) (dg : Measure (LeftQuotient T)) (u : rationalPoints G.G) : Prop :=
  ∃ e : LeftQuotient P → LeftQuotient T,
    MeasurePreserving e ds (dg.restrict (C.sheet T u)) ∧
    ∀ x, e (leftQuotientMap P x) = leftQuotientMap T (C.proj x * u)

end CentralCoverChart
open CentralCoverChart

/-- Change of variables for the integral of III.3.3 on the ambient quotient
by the Levi stabilizer, retaining the multiplicity from the Levi. -/
def CoverSheetsLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G S M N : SourceSpace F}
    (C : CentralCoverChart G S) (D : CentralCoverChart M N)
    (L : SourceLevi G M) (K : SourceLevi S N), C.LeviSquare D L K → C.fullImage.Normal →
    ∀ (H : Subgroup (rationalPoints M.G)) (T : Subgroup (rationalPoints G.G)),
    D.Z ≤ H → T = H.map L.L.chart.i.toMonoidHom →
    C.Z ≤ T ∧ C.doubleCount T = D.doubleCount H ∧
    ∀ (U : Finset (rationalPoints M.G)), D.Representatives U →
    ∀ (P : Subgroup (rationalPoints S.G)) (ds : Measure (LeftQuotient P))
      (dg : Measure (LeftQuotient T)),
    (∀ u ∈ U, C.SheetMeasures P T ds dg (L.L.chart.i u)) →
    ∀ (f g : LeftQuotient T → ℂ) (φ : rationalPoints M.G → LeftQuotient P → ℂ),
    Integrable f dg → (∀ x, g (leftQuotientMap T x) =
      (if T ≤ G.D.ω.ker then (G.D.ω x : ℂ) else 0) * f (leftQuotientMap T x)) →
    (∀ u ∈ U, ∀ x, φ u (leftQuotientMap P x) = f (leftQuotientMap T (C.proj x * L.L.chart.i u))) →
    Integrable g dg ∧ (∀ u ∈ U, Integrable (φ u) ds) ∧
    (D.doubleCount H : ℂ)⁻¹ * (∫ x, g x ∂dg) = (U.card : ℂ)⁻¹ *
      ∑ u ∈ U, (G.D.ω (L.L.chart.i u) : ℂ) * ∫ y, φ u y ∂ds

#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.SheetMeasures
#check Langlands.Stabilization.Local.Weighted.CoverSheetsLaws
end Langlands.Stabilization.Local.Weighted
