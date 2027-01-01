import Langlands.Stabilization.Local.Weighted.Expansions.ChamberProjection
import Langlands.Stabilization.Local.Weighted.Expansions.RationalSlice

/-! # Restricted traces and the horizontal weighted coefficient -/

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral WeightedPadic
open MeasureTheory HarmonicAnalysis BaseChange
open scoped CategoryTheory.MonObj Endoscopy.SimultaneousTransfer.PointInstances Spectral
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u r

set_option maxHeartbeats 4800000 in
/-- Equality of the two left sides in MW III.2.6 (1) and (2) on the restricted
spaces, with the ambient chamber weight and the translated origin operators. -/
def RestrictedCoefficientStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G H X M : SourceSpace F}
    (L₀ : SourceLevi G H) {L : SourceLevi X M}
    (PX : TestRestriction G X) (PM : TestRestriction H M)
    (AX : HeightInclusion PX) (AM : HeightInclusion PM),
    (∀ m, PX.j (L₀.L.chart.j m) = L.L.chart.j (PM.j m)) →
    ∀ {D : Type} [CommGroup D] [TopologicalSpace D] [IsTopologicalGroup D]
      [T2Space D] [LocallyCompactSpace D] [TotallyDisconnectedSpace D]
      [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
      [MeasurableSpace (PontryaginDual D)] [BorelSpace (PontryaginDual D)]
      (T : TwistExtension (rationalPoints.mapEquiv G.α) (rationalPoints X.G) D)
      (V : TwistExtension (rationalPoints.mapEquiv H.α) (rationalPoints M.G) D),
    T.Untwists → V.Untwists → PX.i = T.i → PX.j = T.j → PM.i = V.i → PM.j = V.j →
    Finite (D ⧸ (Subgroup.center (rationalPoints M.G)).map V.q) →
    (∀ x, T.q (rationalPoints.mapEquiv X.α x) = T.q x) →
    (∀ m, T.q (L.L.chart.j m) = V.q m) →
    ∀ (dD : Measure D) [dD.IsHaarMeasure],
    LevelVolume T.i T.q G.D.dg X.D.dg dD → LevelVolume V.i V.q H.D.dg M.D.dg dD →
    ∀ {E A Y Z : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup A] [Module ℝ A]
      [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
      {Λ : AddSubgroup E} {Γ : AddSubgroup A} {Δ : AddSubgroup Y} {N : AddSubgroup Z}
      {e : Weighted.HeightImage M.α ≃+ Λ} (a : Weighted.HeightImage X.α ≃+ Γ)
      {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
      {R : Finset B} {b : Submodule ℝ B} (C : RationalChambers L e R b),
    FullLattice Λ → FullLattice Γ → AdmissibleCharacter X →
    (∀ τ : TemperedOmega.{u} M, C.HasCofinalWeights τ) →
    ∀ (j : Λ ≃+ Δ × N) (h : D →* Multiplicative N) (p : Γ →+ N),
    (∀ x, (j x).2 = p (projectLinear L e a x)) →
    (∀ y, p ((basedAmbient L a).height y) = (h (T.q y)).toAdd) →
    ∀ (K : OpenSubgroup D)
      (dq : Measure (RealTorus Δ)) [IsProbabilityMeasure dq]
      (du : Measure (RealTorus N)) [IsProbabilityMeasure du]
      (dt : Measure (RealTorus Λ)) [dt.IsAddHaarMeasure] [IsProbabilityMeasure dt]
      (S : HeightAxes j h K dD dq du dt)
      (J : RationalFamily.{u} X M Λ) (Φ : PhiMap X M),
    C.IsWeightedFamily J → IsRationalPhi L e dt J Φ →
    ∃ (RX : AlmostRestriction PX) (RM : AlmostRestriction PM),
      RX.Compatible AX ∧ RM.Compatible AM ∧
      ∀ τ : TemperedOmega.{u} M,
      ∃ R₀ P W, SameRestriction C.baseChart e τ R₀ ∧ Induces C.baseChart e τ R₀ P ∧
        C.IsWeight τ W ∧ J τ = P.weightedCharacter X.D.dg W ∧
        ∃ (hr : ∀ t, IsAdmissible ((P.ρ t).comp T.i))
          (hv : IsAdmissible (τ.π.representation.comp V.i)),
        ∀ (f : (Weighted.twistedHeight X.α).ac) (φ : (Weighted.twistedHeight M.α).ac),
          (Weighted.sourceChart M).almost.classOf φ = Φ f →
          (Weighted.sourceChart H).almost.classOf (RM.test φ) = RM.res (Φ f) ∧
          ∀ y : Weighted.HeightImage H.α,
          let g := (Weighted.twistedHeight G.α).slice (Weighted.leviHeight L₀.L y) (RX.test f)
          let I := fun t => twistedDistribution G.D.dg ((P.ρ t).comp T.i) (hr t)
            ((P.ρ t T.t).comp ((P.origin t).comp (W t))) g
          twistedDistribution H.D.dg (τ.π.representation.comp V.i) hv
            ((τ.π.representation V.t).comp τ.A.toLinearMap)
            ((Weighted.twistedHeight H.α).slice y (RM.test φ)) =
            heightCoefficient dq (fun s => I (S.join (s, 0))) (j (e (AM.embed y))).1

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.RestrictedCoefficientStatement
