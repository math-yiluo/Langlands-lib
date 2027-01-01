import Langlands.Stabilization.Local.WeightedPadic.DescentFromBlocks
import Langlands.Stabilization.Local.WeightedPadic.TwistedStages

/-! # Specializing an induced chamber weight along outer twists -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v w r

open TraceFormula.Ordinary.WeightedCharacter

/-- A continuous function agreeing generically with the induced weights of
composite compressions gives the outer weighted character on every inner model. -/
def ShiftedStageWeightStatement : Prop :=
  BlockRegularityStatement.{u,v,r} → BlockRegularityStatement.{u,w,r} →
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
    ∀ (J : RationalFamily.{u} X M Λ), C.IsWeightedFamily J →
    ∀ (f : SchwartzBruhat (rationalPoints X.G)), Continuous (fun s => J π s f) →
    ∀ K : OpenSubgroup (rationalPoints X.G), K.toSubgroup ≤ G.A.baseChart.L.chart.K →
      f ∈ Hecke.TestFunction.biInvariant K.toSubgroup K.toSubgroup →
    ∀ g : RealTorus Γ → ℂ, Continuous g →
    ∀ S : Set (RealTorus Γ), Dense S →
      (∀ t ∈ S, ∃ A : G.A.Compression τ t f, A.level = K ∧ t ∈ A.S ∧
        HasWeight R b (inducedFamily R b G.a A.raw) (g t)) →
      J π 0 f = g ν

#check ShiftedStageWeightStatement

end Langlands.Stabilization.Local.WeightedPadic
