import Langlands.Stabilization.Local.Weighted.Expansions.HeightAxes
import Langlands.Stabilization.Local.WeightedPadic.TemperedOmegaTwist

/-! # Compact character averaging for a single Levi height -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral WeightedPadic
open MeasureTheory HarmonicAnalysis BaseChange
open scoped CategoryTheory.MonObj Endoscopy.SimultaneousTransfer.PointInstances Spectral Classical
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F} {D : Type} [CommGroup D]
  [TopologicalSpace D] {K : OpenSubgroup D}

/-- Tempered twists by the compact characters, with the original origin operator. -/
structure LeviTwists (τ : TemperedOmega.{u} M) (q : rationalPoints M.G →* D)
    (extend : (K →* ℂˣ) → D →* ℂˣ) where
  twist : ∀ χ : K →* ℂˣ, Continuous χ → TemperedOmega.{u} M
  realizes : ∀ χ hc, ∃ ho hu ha,
    twist χ hc = τ.unitaryTwist ((extend χ).comp q) ho hu ha

/-- Extend evaluations by zero at discontinuous algebraic characters. -/
def LeviTwists.values {τ : TemperedOmega.{u} M} {q : rationalPoints M.G →* D}
    {extend : (K →* ℂˣ) → D →* ℂˣ} (U : LeviTwists (K := K) τ q extend)
    (B : TemperedOmega.{u} M → ℂ) (χ : K →* ℂˣ) : ℂ :=
  if hc : Continuous χ then B (U.twist χ hc) else 0

set_option maxHeartbeats 2400000 in
/-- MW III.2.6(2) on tests supported over one quotient height. -/
def LeviSliceStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F}
    {G D : Type} [Group G] [CommGroup D] [TopologicalSpace G] [TopologicalSpace D]
    [IsTopologicalGroup G] [IsTopologicalGroup D] [T2Space G] [T2Space D]
    [LocallyCompactSpace G] [LocallyCompactSpace D]
    [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace D]
    [SecondCountableTopology G] [SecondCountableTopology D]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace D] [BorelSpace D]
    [MeasurableSpace (PontryaginDual D)] [BorelSpace (PontryaginDual D)]
    {θ : G ≃* G} (T : TwistExtension θ (rationalPoints M.G) D),
    T.Untwists → Finite (D ⧸ (Subgroup.center (rationalPoints M.G)).map T.q) →
    (∀ y, T.q (rationalPoints.mapEquiv M.α y) = T.q y) →
    ∀ (dg : Measure G) [dg.IsHaarMeasure] (dD : Measure D) [dD.IsHaarMeasure],
    LevelVolume T.i T.q dg M.D.dg dD →
    ∀ {E Y Z : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup Y] [Module ℝ Y]
      [AddCommGroup Z] [Module ℝ Z] {Λ : AddSubgroup E} {Δ : AddSubgroup Y} {N : AddSubgroup Z}
      {j : Λ ≃+ Δ × N} {h : D →* Multiplicative N} {K : OpenSubgroup D}
      {dq : Measure (RealTorus Δ)} [IsProbabilityMeasure dq]
      {du : Measure (RealTorus N)} [IsProbabilityMeasure du]
      {dt : Measure (RealTorus Λ)} [dt.IsAddHaarMeasure] [IsProbabilityMeasure dt]
      (S : HeightAxes j h K dD dq du dt) (τ : TemperedOmega.{u} M),
    ∃ (U : LeviTwists (K := K) τ T.q S.extend) (hr : IsAdmissible (τ.π.representation.comp T.i)),
      ∀ f : SchwartzBruhat (rationalPoints M.G),
      (∀ y, f y ≠ 0 → h (T.q y) = h (T.q T.t)) →
      ∃ g : SchwartzBruhat G, (∀ y, g y = f (T.j y)) ∧
        let J := U.values (fun σ => σ.trace f)
        (Function.support J).Finite ∧
        twistedDistribution dg (τ.π.representation.comp T.i) hr
            ((τ.π.representation T.t).comp τ.A.toLinearMap) g =
          (dD.real (K : Set D) : ℂ)⁻¹ * ∑ᶠ χ : K →* ℂˣ, (S.extend χ (T.q T.t) : ℂ)⁻¹ * J χ

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.LeviSliceStatement
