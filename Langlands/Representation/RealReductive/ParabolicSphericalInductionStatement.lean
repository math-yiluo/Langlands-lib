import Langlands.Representation.RealReductive.LeviGroup
import Langlands.Representation.RealReductive.SphericalFunctionProduct

/-! # The compact Levi average of the Iwasawa weight -/

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory

universe u v

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- For compatible Iwasawa coordinates of a real reductive group and the
zero Levi of a parabolic, the compact Levi average of the ambient Iwasawa
weight is the Levi spherical function times the parabolic half-density.
This is the inner compact integral in Knapp (1986), Proposition 7.14,
expressed using the `ANK` order. -/
def ParabolicSphericalInductionStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R),
    ∃ (dM : P.zeroLevi.IwasawaCoordinates) (dG : R.IwasawaCoordinates),
      ∀ (m : P.zeroLeviSubgroup) (X : P.splitPart) (n : P.nilradicalSubgroup)
        (k : R.maximalCompact),
        (∫ j : P.zeroLevi.maximalCompact,
          dG.iwasawaWeight
            (((j : P.zeroLeviSubgroup) : G) *
              ((m : G) * R.exp ⟨X, P.splitPart_le X.2⟩ * (n : G) * (k : G)))
          ∂HarishChandraSchwartz.normalizedHaar P.zeroLevi.maximalCompact) =
          Real.exp (P.rho X) * RealReductiveGroup.sphericalXi dM m

end Langlands.RealReductive
