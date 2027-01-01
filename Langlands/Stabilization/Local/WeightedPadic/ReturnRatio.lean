import Langlands.Stabilization.Local.WeightedPadic.BlockAssembly

/-! # One-variable ratios of adjacent return scalars -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open WeightedReal.RegularWeight
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u v r

/-- On a common scalar summand the base return is constant. Adjacent eigenvalue
ratios are rational functions of a single phase with neither zeros nor poles on
that phase's image of the regular set. -/
def ReturnRatioStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {e : Weighted.HeightImage M.α ≃+ Λ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L e R a) (τ : TemperedOmega.{u} M),
    FullLattice Λ → ∀ N D S, C.HasStandardPairs τ N D S →
    ∀ (T : D.H →L[ℂ] D.H) (b : ↥(parabolics R a) → RealTorus Λ → ℂ), T ≠ 0 →
    (∀ P, ContinuousOn (b P) S ∧ ∀ s ∈ S, b P s ≠ 0 ∧
      product a (D.J s) (D.opp s) P.val 0 * T = b P s • T) →
    (∃ c : ℂ, c ≠ 0 ∧ ∀ s ∈ S, b C.A.base s = c) ∧
    ∀ (P Q : ↥(parabolics R a)) (v : a), IsAdjacentAlong R a P.val Q.val v →
    ∀ g : Λ, (∀ x : Λ, (∃ c : ℝ, C.realize x.val = c • v) ↔ ∃ n : ℤ, n • g = x) →
    ∃ p q : Polynomial ℂ, ∀ s ∈ S, p.eval (phase g s) ≠ 0 ∧ q.eval (phase g s) ≠ 0 ∧
      p.eval (phase g s) * b P s = q.eval (phase g s) * b Q s

#check ReturnRatioStatement

end Langlands.Stabilization.Local.WeightedPadic
