import Langlands.Representation.RealReductive.DiscreteEllipticOrthogonalityReductionProof
import Langlands.Representation.RealReductive.DiscreteCoefficientCuspidality
import Langlands.Representation.RealReductive.ConnectedCharacterWeight
import Langlands.Representation.RealReductive.InnerOrbitalExtension

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

namespace InnerOrbital

open private replay substConstants from
  Langlands.Representation.RealReductive.InnerOrbitalExtension
open Lean Meta Elab Tactic

local elab "replay_character_weight" : tactic => withMainContext do
  let n := ``RealReductiveGroup.temperedCharacterWeightIntegrable_of_connectedRealPoints
  let (_, s) ← (replay n).run {}
  let result := substConstants s (mkConst n [.param `u, .param `v, .param `w])
  closeMainGoalUsing `replay_character_weight fun _ _ => pure result

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
theorem temperedCharacterWeightIntegrable_of_denseInner :
    ∀ {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
      [TopologicalSpace A] [IsModuleTopology ℝ A]
      {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      (S : RealReductiveGroup A H) [MeasurableSpace S.zeroGroup] [BorelSpace S.zeroGroup],
      DenseInner S → TemperedCharacterWeightIntegrableStatement.{u,v,w} S := by
  replay_character_weight

end InnerOrbital

/-- The diagonal coefficient of every nonzero compact-finite vector detects equivalence
of discrete series through its elliptic moment against the second character. -/
theorem discreteEllipticOrthogonality
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) : DiscreteEllipticOrthogonalityStatement.{u,v,w} R := by
  intro hG
  refine discreteEllipticOrthogonalityReduction R (discreteCoefficientCuspidality R) ?_ hG
  intro _ _
  exact InnerOrbital.temperedCharacterWeightIntegrable_of_denseInner R
    (InnerOrbital.of_connected R R.isInnerType_of_connectedSpace)

end Langlands.RealReductive
