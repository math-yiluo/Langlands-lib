import Langlands.Stabilization.Conventions.WeylComparison
import Langlands.TraceFormula.Local.FullLevi
import Langlands.Endoscopy.SimultaneousTransfer.MatchingRows

/-! # Discriminant and rational component factors in the full Levi -/

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Stabilization.Conventions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TraceFormula TraceFormula.Local
open HarmonicAnalysis QuotientIntegration Langlands.Stabilization.Geometric
open scoped Endoscopy.SimultaneousTransfer.PointInstances

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

/-- Comparison with the full Levi at semisimple points, the transfer source
at regular points and the ordinary orbit at the identity twist. -/
def OrbitalComparisonStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (K : Subgroup (rationalPoints G))
    (hc : IsCompact (K : Set (rationalPoints G))) (ho : IsOpen (K : Set (rationalPoints G))),
    (∀ (θ : G ≅ G) (hθ : FiniteGeometricOuterOrder θ)
      {p : rationalPoints G} (S : SemisimpleModel θ p)
      {dg : Measure (rationalPoints G)} [dg.IsHaarMeasure]
      (m : OrbitMeasure dg (neutralPoints S.i))
      (ω : rationalPoints G →* ℂˣ), Continuous (fun g => (ω g : ℂ)) →
      ∀ f : SchwartzBruhat (rationalPoints G),
      let B := rationalTwist θ
      let H := neutralPoints S.i
      let Z := B.centralizer p
      let h : H ≤ Z := (schemeCentralizer G θ p S.Z S.i S.represents).2.1
      let J := fullSemisimpleJ hG θ hθ K hc ho S m ω f
      let d : ℂ := Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (chartDiscriminant θ p))
      let k := componentIndex H Z
      J = d * orbital B p h m ω f ∧
      k = Nat.card (IdentityComponent.RationalComponentQuotient S.Z) ∧
      ∀ n : OrbitMeasure dg Z, Nonempty (Components h m n) →
        m.ν.map (leftQuotientProjection h) = (k : ℝ≥0∞) • n.ν ∧
        (¬ Z ≤ ω.ker → J = 0) ∧
        (k : ℂ)⁻¹ * J = d * orbital B p le_rfl n ω f ∧
        (ω = 1 → (k : ℂ)⁻¹ * J =
          d * twistedOrbitalIntegral (rationalPoints.mapEquiv θ) p n.ν f)) ∧
    (∀ {θ : G ≅ G} (D : Source θ) (h : D.Converges) (p : Regular θ)
      (f : SchwartzBruhat (rationalPoints G)),
      let J := fullSemisimpleJ hG θ D.finiteOrder K hc ho (D.model p).toSemisimpleModel
        (D.neutral p) D.ω f
      J = D.normalized h p f ∧ (D.index p : ℂ)⁻¹ * J = D.fullIntegral p f) ∧
    ∃ hθ : FiniteGeometricOuterOrder (Iso.refl G),
      ∀ {p : rationalPoints G} (S : SemisimpleModel (Iso.refl G) p)
        {dg : Measure (rationalPoints G)} [dg.IsHaarMeasure]
        (m : OrbitMeasure dg (neutralPoints S.i)),
        let Z := twistedCentralizer (MonoidHom.id (rationalPoints G)) p
        let k := componentIndex (neutralPoints S.i) Z
        let d : ℂ := Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant hG p))
        ∃ h : neutralPoints S.i ≤ Z, ∀ f : SchwartzBruhat (rationalPoints G),
          let J := fullSemisimpleJ hG (Iso.refl G) hθ K hc ho S m 1 f
          J = d * orbitalIntegral p (m.ν.map (leftQuotientProjection h)) f ∧
          ∀ n : OrbitMeasure dg Z, Nonempty (Components h m n) →
            (k : ℂ)⁻¹ * J = d * orbitalIntegral p n.ν f

end Langlands.Stabilization.Conventions
