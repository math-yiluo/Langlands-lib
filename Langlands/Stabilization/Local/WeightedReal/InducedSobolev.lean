import Langlands.Stabilization.Local.WeightedReal.CommonTwist
import Langlands.Stabilization.Local.WeightedReal.InducedMultiplicity
import Langlands.Stabilization.Local.WeightedReal.CompactCasimir
import Langlands.Stabilization.Local.WeightedReal.SobolevWeight

/-! # Compact Sobolev bounds independent of induction exponent -/

noncomputable section

open Langlands Langlands.Archimedean Langlands.LinearLieGroup
  Langlands.RealReductive Langlands.RealReductive.InfinitesimalBound

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- Unitarity on the imaginary axis, uniform multiplicity bounds and transfer of
finite-vector estimates for powers of the shifted compact Casimir from zero. -/
def InducedSobolevStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup),
    σ.IsUnitary → IsAdmissibleFinite P.zeroLevi σ →
    let π := P.normalizedInduction σ 0
    ∃ C : ℕ, HasKTypeMultiplicityBound P.zeroLevi σ C ∧
    ∀ ν : P.ComplexDual,
      let ρ := commonInduction P σ ν
      ((∀ t, (ν t).re = 0) → ρ.IsUnitary) ∧
      IsAdmissibleLC ρ.action R.maximalCompact ∧ HasKTypeMultiplicityBound R ρ C ∧
      ∀ (l : ℕ) (Y : Module.Basis (Fin l) ℝ R.lieAlgebra) (s : Fin l → ℝ), IsAdapted Y s →
        ∀ (n : ℕ) (D : Submodule ℂ π.Space) (W : D →ₗ[ℂ] π.Space) (M : ℝ),
          let z := (1 - R.casimir Y (kWeight s)) ^ n
          FiniteSobolevBound R ρ D W z M ↔ FiniteSobolevBound R π D W z M

end Langlands.Stabilization.Local.WeightedReal
