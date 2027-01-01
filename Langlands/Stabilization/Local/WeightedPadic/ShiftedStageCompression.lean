import Langlands.Stabilization.Local.WeightedPadic.DescentFromBlocks
import Langlands.Stabilization.Local.WeightedPadic.TwistedStages

/-! # Compressed test actions under induction in stages with an outer shift -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v w r

/-- In the compact pictures the same identification of fixed spaces works for all
outer twists. The inner twisted origin contributes a scalar phase to the action. -/
def ShiftedStageCompressionStatement : Prop :=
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
      ∃ i : W.H ≃ₗ[ℂ] V.H,
        (∀ x k, k ∈ C.baseChart.L.chart.K →
          (V.incl (i x)).val k = (m.T ((W.incl x).val k)).val 1) ∧
        ∀ (s : RealTorus Λ) (f : SchwartzBruhat (rationalPoints X.G))
          (U : G.A.Space τ →ₗ[ℂ] V.H),
          (∀ R₀ P, SameRestriction G.A.baseChart d τ R₀ → Induces G.A.baseChart d τ R₀ P →
            (P.integrated X.D.dg (ν + pull s) f).val = V.incl.comp U) →
          ∃ U' : C.Space π →ₗ[ℂ] W.H,
            (∀ R₀ P, SameRestriction C.baseChart e π R₀ → Induces C.baseChart e π R₀ P →
              (P.integrated X.D.dg s f).val = W.incl.comp U') ∧
            ∀ x, i (U' (W.incl x)) =
              phase (e ((Weighted.twistedHeight M.α).height (Q.L.chart.j 1))) s • U (V.incl (i x))

#check ShiftedStageCompressionStatement

end Langlands.Stabilization.Local.WeightedPadic
