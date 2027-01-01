import Langlands.Stabilization.Local.WeightedPadic.StageCompression
import Langlands.Stabilization.Local.WeightedPadic.ProjectedDenominator

/-! # Standard operators in stages on a translated torus -/

open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v w r

/-- On each chamber extension choose two composite fractions with generically
nonzero denominators along every translate. They recover the given composite
block on the common domain and compare with the outer operators wherever the
outer block is regular and both new denominators are nonzero. -/
def ShiftedStageIntertwiningStatement : Prop :=
  ProjectedDenominatorStatement.{u,v,w,r} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M N : SourceSpace F}
    {L : SourceLevi X M} {Q : SourceLevi M N}
    {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
    {e : Weighted.HeightImage M.α ≃+ Λ} {d : Weighted.HeightImage N.α ≃+ Γ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {b : Submodule ℝ B} {C : RationalChambers L e R b}
    (G : DescentGeometry C Q d) {τ : TemperedOmega.{u} N} {π : TemperedOmega.{u} M}
    {ν : RealTorus Γ} (m : InnerModel Q d τ ν π),
    FullLattice Λ → FullLattice Γ → AdmissibleCharacter X →
    ∀ (pull : RealTorus Λ →+ RealTorus Γ), DualProjection (projectLinear Q d e) pull →
    ∀ {K : OpenSubgroup (rationalPoints X.G)} (W : C.Block π) (V : G.A.Block τ)
      {S : Set (RealTorus Λ)} {S' : Set (RealTorus Γ)},
      C.IsWeightBlock π K W S → G.A.IsWeightBlock τ K V S' →
      ∀ i : W.H ≃ₗ[ℂ] V.H,
        (∀ x k, k ∈ C.baseChart.L.chart.K →
          (V.incl (i x)).val k = (m.T ((W.incl x).val k)).val 1) →
        ∀ T : ↥(parabolics R b), ∃ U : ↥(parabolics R G.a), T.val ⊆ U.val ∧
        ∃ (j : W.K T.val ≃ₗ[ℂ] V.K U.val) (c c' : ℂ)
          (J : IntertwinerFraction Γ V.H (V.K U.val))
          (J' : IntertwinerFraction Γ (V.K U.val) V.H),
          c ≠ 0 ∧ c' ≠ 0 ∧
          (∀ t : RealTorus Γ,
            let A := {s | laurent J.den (fun y => phase y (t + pull s)) ≠ 0}
            let A' := {s | laurent J'.den (fun y => phase y (t + pull s)) ≠ 0}
            IsOpen A ∧ Dense A ∧ IsOpen A' ∧ Dense A') ∧
          (∀ t ℓ, let z := t + G.A.shift ℓ
            z ∈ S' → laurent J.den (fun y => phase y z) ≠ 0 →
            laurent J'.den (fun y => phase y z) ≠ 0 →
            V.J t U.val ℓ = J.imaginary z ∧ V.opp t U.val ℓ = J'.imaginary z) ∧
          ∀ s ℓ, let z := ν + pull s + G.A.shift (extendParam b G.a ℓ)
            s + C.shift ℓ ∈ S → laurent J.den (fun y => phase y z) ≠ 0 →
            laurent J'.den (fun y => phase y z) ≠ 0 →
            (J.imaginary z).IsInvertible ∧ (J'.imaginary z).IsInvertible ∧
            (∀ x, j (W.J s T.val ℓ x) = c • J.imaginary z (i x)) ∧
            (∀ y, i (W.opp s T.val ℓ y) = c' • J'.imaginary z (j y))

#check ShiftedStageIntertwiningStatement

end Langlands.Stabilization.Local.WeightedPadic
