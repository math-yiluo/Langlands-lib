import Langlands.Representation.RealReductive.DiscreteEllipticOrthogonalityReductionStatement
import Langlands.Representation.RealReductive.DiscreteSeriesCharacterSelfPairing
import Langlands.Representation.RealReductive.CuspCartanOrbitalVanishing

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

open MeasureTheory
open scoped _root_.InnerProductSpace

/-- The elliptic moment detects equivalence by global coefficient orthogonality. -/
theorem discreteEllipticOrthogonalityReduction
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) : DiscreteEllipticOrthogonalityReductionStatement.{u,v,w} R := by
  intro hCusp hWeight hG h 𝔱 h𝔱 _ _ μ hμ _ _ τ hτ hp π σ hiπ hdπ hiσ hdσ x hx hx0 Θ hΘ
  have hI := R.isInnerType_of_connectedSpace
  have hc := hCusp hI h μ hμ π hiπ hdπ x hx x hx
  have hf : Continuous (fun g : G => ⟪x, π.action g⁻¹ x⟫_ℂ) :=
    (continuous_inner_action_right (π := π) x x).comp continuous_inv
  have hloc := hc.integral_mul_discreteSeriesCharacter (τ := τ) hf h𝔱 hWeight hiσ hdσ hΘ
  constructor
  · intro hn
    apply isEquivalent_of_discreteSeries_character_integral_ne_zero hI h hiπ hdπ hiσ hdσ hx hΘ
    have : Finite (R.cartanWeylGroup 𝔱) :=
      R.finite_cartanWeylGroup_of_thetaStable hI h𝔱.isThetaStableCartan
    rw [hloc]
    exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos))) hn
  · intro he hn
    have hInt := hc.integrable_mul_discreteSeriesCharacter hf h𝔱 hWeight hiσ hdσ hΘ
    apply discreteSeries_character_integral_ne_zero_of_isEquivalent hI h hiπ hdπ hx hx0 hΘ hInt he
    rw [hloc, hn, mul_zero]

end Langlands.RealReductive
