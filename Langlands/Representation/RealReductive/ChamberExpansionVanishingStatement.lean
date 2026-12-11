import Langlands.Representation.RealReductive.CoefficientAsymptoticsStatement

/-! # Vanishing of a normalized expansion on the open minimal chamber -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v x

/-- In inner type, for a minimal parabolic pair, take the coefficient polynomials of a
normalized expansion at one argument. If every exponent with a nonzero polynomial lies in a
finite set minus sums of positive restricted roots, and the expansion converges absolutely
with sum zero at every point of the open positive chamber, then every coefficient polynomial
is zero. -/
def ChamberExpansionVanishingStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G), R.IsInnerType →
    ∀ (P : ParabolicPair R), P.IsMinimal →
    ∀ (X : Type x) (E : CoefficientExpansion P X) (a : X)
      (S : Set P.ComplexDual), S.Finite →
      (∀ ν, E.polynomial ν a ≠ 0 →
        ∃ μ ∈ S, ∃ η ∈ AddSubmonoid.closure P.positiveRoots,
          ν = μ - ParabolicPair.ComplexDual.ofReal (P := P) η) →
      (∀ H ∈ P.openPositiveChamber,
        Summable (fun ν => ‖E.term ν a H‖) ∧ HasSum (fun ν => E.term ν a H) 0) →
      ∀ ν, E.polynomial ν a = 0

end Langlands.RealReductive
