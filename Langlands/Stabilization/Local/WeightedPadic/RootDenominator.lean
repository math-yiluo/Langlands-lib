import Langlands.Stabilization.Local.WeightedPadic.StandardOperatorLaws

/-! # Denominators indexed by separating roots -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u v r

/-- A product of nonzero Laurent polynomials along the separating root lines clears a
standard operator. The identity after cross multiplication holds on the whole complex torus. -/
def RootDenominatorStatement : Prop :=
  StandardCompositionStatement.{u,v,r} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {e : Weighted.HeightImage M.α ≃+ Λ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L e R a) (τ : TemperedOmega.{u} M),
    FullLattice Λ → ∀ (N : OpenSubgroup (rationalPoints X.G)), N.toSubgroup ≤ C.baseChart.L.chart.K →
    ∀ (P Q : ↥(parabolics R a))
      {H K : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
      [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]
      (i : H →ₗ[ℂ] sections (C.chart P) e τ 0) (j : K →ₗ[ℂ] sections (C.chart Q) e τ 0),
      FixedBlock (C.chart P) e τ N i → FixedBlock (C.chart Q) e τ N j →
    ∀ (m : RadicalMeasure (C.chart P) (C.chart Q)) (A : IntertwinerFraction Λ H K),
      A.Continues (C.chart P) (C.chart Q) e τ m i j →
      ∃ (p : Λ →₀ (H →L[ℂ] K)) (q : B → Λ →₀ ℂ),
        (∀ β ∈ Q.val \ P.val, q β ≠ 0 ∧
          ∀ y ∈ (q β).support, ∃ c : ℝ, C.realize y.val = c • restrictedRoot a β) ∧
        ∀ z : ComplexTwist Λ,
          (∏ β ∈ Q.val \ P.val, laurent (q β) (twistValues z)) • laurent A.num (twistValues z) =
            laurent A.den (twistValues z) • laurent p (twistValues z)

#check RootDenominatorStatement

end Langlands.Stabilization.Local.WeightedPadic
