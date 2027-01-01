import Langlands.Stabilization.Local.WeightedPadic.BlockAssembly

/-! # Joint scalar return operators on full fixed blocks -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open WeightedReal.RegularWeight
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u v r

/-- Simultaneous spectral projections for all standard returns at the base
chamber. The projections commute with mixed products at different twists. -/
def ReturnSplittingStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {e : Weighted.HeightImage M.α ≃+ Λ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L e R a) (τ : TemperedOmega.{u} M),
    FullLattice Λ → ∀ N D S, C.HasStandardPairs τ N D S →
    ∃ (n : ℕ) (T : Fin n → D.H →L[ℂ] D.H), ∑ i, T i = 1 ∧ ∀ i,
      T i ≠ 0 ∧ T i * T i = T i ∧ (∀ j, i ≠ j → T i * T j = 0) ∧
      ∀ P ∈ parabolics R a,
        (∀ s ∈ S, ∀ t ∈ S, Commute (T i) ((D.opp s P 0).comp (D.J t P 0))) ∧
        ∃ b : RealTorus Λ → ℂ, ContinuousOn b S ∧ ∀ s ∈ S, b s ≠ 0 ∧
          product a (D.J s) (D.opp s) P 0 * T i = b s • T i

#check ReturnSplittingStatement

end Langlands.Stabilization.Local.WeightedPadic
