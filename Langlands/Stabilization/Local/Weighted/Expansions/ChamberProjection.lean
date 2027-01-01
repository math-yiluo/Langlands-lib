import Langlands.Stabilization.Local.Weighted.Expansions.HeightAxes
import Langlands.Stabilization.Local.WeightedPadic.CofinalWeightedCharacter

/-! # The height formula for the weighted character of a rational chamber system -/

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral WeightedPadic
open MeasureTheory HarmonicAnalysis BaseChange
open scoped CategoryTheory.MonObj Endoscopy.SimultaneousTransfer.PointInstances Spectral
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u r

set_option maxHeartbeats 3200000 in
/-- MW III.2.6(1) for the actual weighted family built from cofinal regular
blocks. Compact characters are evaluated by multiplying the ambient test. -/
def ChamberProjectionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} {L : SourceLevi X M}
    {E A Y Z : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup A] [Module ℝ A]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    {Λ : AddSubgroup E} {Γ : AddSubgroup A} {Δ : AddSubgroup Y} {N : AddSubgroup Z}
    {e : Weighted.HeightImage M.α ≃+ Λ} (a : Weighted.HeightImage X.α ≃+ Γ)
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {b : Submodule ℝ B} (C : RationalChambers L e R b),
    FullLattice Λ → FullLattice Γ → AdmissibleCharacter X →
    (∀ τ : TemperedOmega.{u} M, C.HasCofinalWeights τ) →
    ∀ {G D : Type} [Group G] [CommGroup D] [TopologicalSpace G] [TopologicalSpace D]
      [IsTopologicalGroup G] [IsTopologicalGroup D] [T2Space G] [T2Space D]
      [LocallyCompactSpace G] [LocallyCompactSpace D]
      [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace D]
      [SecondCountableTopology G] [SecondCountableTopology D]
      [MeasurableSpace G] [BorelSpace G] [MeasurableSpace D] [BorelSpace D]
      [MeasurableSpace (PontryaginDual D)] [BorelSpace (PontryaginDual D)]
      {θ : G ≃* G} (T : TwistExtension θ (rationalPoints X.G) D)
      (dg : Measure G) [dg.IsHaarMeasure] (dD : Measure D) [dD.IsHaarMeasure],
    T.Untwists → LevelVolume T.i T.q dg X.D.dg dD →
    ∀ (j : Λ ≃+ Δ × N) (h : D →* Multiplicative N) (p : Γ →+ N),
    (∀ x, (j x).2 = p (projectLinear L e a x)) →
    (∀ y, p ((basedAmbient L a).height y) = (h (T.q y)).toAdd) →
    ∀ (K : OpenSubgroup D)
      (dq : Measure (RealTorus Δ)) [IsProbabilityMeasure dq]
      (du : Measure (RealTorus N)) [IsProbabilityMeasure du]
      (dt : Measure (RealTorus Λ)) [dt.IsAddHaarMeasure] [IsProbabilityMeasure dt]
      (S : HeightAxes j h K dD dq du dt),
    ∃ J : RationalFamily.{u} X M Λ, C.IsWeightedFamily J ∧
      ∀ τ, ∃ R₀ P W, SameRestriction C.baseChart e τ R₀ ∧ Induces C.baseChart e τ R₀ P ∧
        C.IsWeight τ W ∧ J τ = P.weightedCharacter X.D.dg W ∧
        ∃ hr : ∀ t, IsAdmissible ((P.ρ t).comp T.i), ∀ f : SchwartzBruhat (rationalPoints X.G),
          ∃ (g : SchwartzBruhat G) (φ : (K →* ℂˣ) → SchwartzBruhat (rationalPoints X.G)),
            (∀ y, g y = f (T.j y)) ∧
            (∀ χ : K →* ℂˣ, Continuous χ → ∀ y, φ χ y = (S.extend χ (T.q y) : ℂ) * f y) ∧
            (∀ χ : K →* ℂˣ, ¬ Continuous χ → φ χ = 0) ∧
            (Function.support (fun χ t => J τ t (φ χ))).Finite ∧
            ∀ x, (j x).2 = (h (T.q T.t)).toAdd →
              let I := fun t => twistedDistribution dg ((P.ρ t).comp T.i) (hr t)
                ((P.ρ t T.t).comp ((P.origin t).comp (W t))) g
              heightCoefficient dq (fun s => I (S.join (s, 0))) (j x).1 =
                (dD.real (K : Set D) : ℂ)⁻¹ * ∑ᶠ χ : K →* ℂˣ,
                  (S.extend χ (T.q T.t) : ℂ)⁻¹ * heightCoefficient dt (fun t => J τ t (φ χ)) x

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.ChamberProjectionStatement
