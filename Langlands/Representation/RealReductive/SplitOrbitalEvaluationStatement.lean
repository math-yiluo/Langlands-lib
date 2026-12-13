import Langlands.Representation.RealReductive.CuspidalSplitOrbital

/-! # Evaluation at the identity when all Cartans have positive split rank -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

universe u v

/-- In a connected full group of inner type without compact Cartans, vanishing of the
regular split orbital integrals of a Schwartz function forces its value at one to vanish. -/
def SplitOrbitalEvaluationStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  R.IsInnerType → R.zeroGroup = ⊤ → ConnectedSpace G →
  (¬ ∃ 𝔱 : LieSubalgebra ℝ R.lieAlgebra, R.IsCompactCartan 𝔱) →
  ∀ (d : R.IwasawaCoordinates) (f : R.zeroGroup → ℂ), R.schwartzSpace d f →
    R.HasVanishingSplitOrbitalIntegrals f → f 1 = 0

end Langlands.RealReductive
