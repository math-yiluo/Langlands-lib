import Langlands.Stabilization.Local.WeightedPadic.StageCompression

/-! # Comparison of standard intertwining operators in stages -/

open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v w r

/-- Evaluation of the inner section on the common compact picture identifies
both families of chamber operators up to independent Haar scalars. -/
def StageIntertwiningStatement : Prop :=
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
    ∀ {K : OpenSubgroup (rationalPoints X.G)} (W : C.Block π) (V : G.A.Block τ)
      {S : Set (RealTorus Λ)} {S' : Set (RealTorus Γ)},
      C.IsWeightBlock π K W S → G.A.IsWeightBlock τ K V S' → 0 ∈ S → ν ∈ S' →
      ∀ i : W.H ≃ₗ[ℂ] V.H,
        (∀ x k, k ∈ C.baseChart.L.chart.K →
          (V.incl (i x)).val k = (m.T ((W.incl x).val k)).val 1) →
        StageOperators G ν W V i

#check StageIntertwiningStatement

end Langlands.Stabilization.Local.WeightedPadic
