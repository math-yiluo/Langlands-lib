import Langlands.Stabilization.Local.Weighted.Expansions.LeviSlice
import Langlands.Stabilization.Local.Weighted.Expansions.AlmostRestriction
import Langlands.Stabilization.Local.WeightedPadic.RationalPhi

/-! # Restricting the weighted character map on rational Levi slices -/

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral WeightedPadic
open MeasureTheory HarmonicAnalysis BaseChange
open scoped CategoryTheory.MonObj Endoscopy.SimultaneousTransfer.PointInstances Spectral
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

set_option maxHeartbeats 3200000 in
/-- MW III.2.6 (2) after applying the rational weighted character map. -/
def RationalSliceStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M B : SourceSpace F}
    (L : SourceLevi X M) (P : TestRestriction B M) (A : HeightInclusion P)
    {D : Type} [CommGroup D] [TopologicalSpace D] [IsTopologicalGroup D]
    [T2Space D] [LocallyCompactSpace D] [TotallyDisconnectedSpace D]
    [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
    [MeasurableSpace (PontryaginDual D)] [BorelSpace (PontryaginDual D)]
    (T : TwistExtension (rationalPoints.mapEquiv B.α) (rationalPoints M.G) D),
    T.Untwists → P.i = T.i → P.j = T.j →
    Finite (D ⧸ (Subgroup.center (rationalPoints M.G)).map T.q) →
    (∀ y, T.q (rationalPoints.mapEquiv M.α y) = T.q y) →
    ∀ (dD : Measure D) [dD.IsHaarMeasure], LevelVolume T.i T.q B.D.dg M.D.dg dD →
    ∀ {E Y Z : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup Y] [Module ℝ Y]
      [AddCommGroup Z] [Module ℝ Z] {Λ : AddSubgroup E} {Δ : AddSubgroup Y} {N : AddSubgroup Z}
      (e : Weighted.HeightImage M.α ≃+ Λ) {j : Λ ≃+ Δ × N} {h : D →* Multiplicative N}
      {K : OpenSubgroup D} {dq : Measure (RealTorus Δ)} [IsProbabilityMeasure dq]
      {du : Measure (RealTorus N)} [IsProbabilityMeasure du]
      {dt : Measure (RealTorus Λ)} [dt.IsAddHaarMeasure] [IsProbabilityMeasure dt]
      (S : HeightAxes j h K dD dq du dt),
    (∀ m, (j (e ((Weighted.twistedHeight M.α).height m))).2 = (h (T.q m)).toAdd) →
    ∀ (J : RationalFamily.{u} X M Λ) (Φ : PhiMap X M), IsRationalPhi L e dt J Φ →
    ∃ R : AlmostRestriction P, R.Compatible A ∧
      ∀ τ : TemperedOmega.{u} M,
      ∃ (U : LeviTwists (K := K) τ T.q S.extend) (hr : IsAdmissible (τ.π.representation.comp T.i)),
        ∀ (f : (Weighted.twistedHeight X.α).ac) (φ : (Weighted.twistedHeight M.α).ac),
          (Weighted.sourceChart M).almost.classOf φ = Φ f →
          (Weighted.sourceChart B).almost.classOf (R.test φ) = R.res (Φ f) ∧
          ∀ a : Weighted.HeightImage B.α,
          let y := A.embed a
          let g := (Weighted.twistedHeight X.α).slice (Weighted.leviHeight L.L y) f
          let c := U.values (fun σ => rationalCoefficient e dt J σ y g)
          (j (e y)).2 = (h (T.q T.t)).toAdd ∧ (Function.support c).Finite ∧
          twistedDistribution B.D.dg (τ.π.representation.comp T.i) hr
              ((τ.π.representation T.t).comp τ.A.toLinearMap)
              ((Weighted.twistedHeight B.α).slice a (R.test φ)) =
            (dD.real (K : Set D) : ℂ)⁻¹ * ∑ᶠ χ : K →* ℂˣ, (S.extend χ (T.q T.t) : ℂ)⁻¹ * c χ

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.RationalSliceStatement
