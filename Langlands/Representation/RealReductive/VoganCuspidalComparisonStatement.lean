import Langlands.Representation.RealReductive.CuspidalStagesPairModule
import Langlands.Representation.RealReductive.VoganThetaLeviInnerType

/-! # Comparing the cuspidal summands with refined standard modules -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- On the canonical modules of smooth compact-finite vectors, the cuspidal
summands give a refined standard decomposition for every matching character. -/
def VoganCuspidalComparisonStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
    [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  R.IsConnectedRealPoints →
  ∀ (P : ParabolicPair R) (δ : HilbertRepresentation.{v, max v w} P.zeroLeviSubgroup)
    (ν : P.ComplexDual), IsVoganCuspidalRepresentation P δ →
    ∀ (d : CuspidalInductionStages P δ ν) (S : CuspidalInductionSummands d)
      (γ : VoganCharacterData R), γ.HasCuspidalData P δ ν →
      γ.IsRefinedStandardDecomposition
        (hilbertPairModule R (d.fullParabolic.normalizedInduction d.onFull d.fullExponent))
        (fun i => hilbertPairModule R (S.induce i))

end Langlands.RealReductive
