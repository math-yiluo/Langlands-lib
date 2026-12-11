import Langlands.Representation.RealReductive.InductionBasicStatement

/-! # Induction in stages for normalized parabolic induction -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- For every linear real reductive group, every parabolic pair `P` and every parabolic pair
`Q` of the zero Levi of `P`, normalized induction in stages through `Q` and then `P` is
isometrically isomorphic, as a representation of `G`, to normalized induction from the refined
parabolic pair (`HasParabolicInductionInStages`). This is the induction-in-stages clause of
`InductionBasicStatement`, without the inner-type hypothesis. See Knapp 1986, §VII.2, (7.5),
printed p. 171. -/
def InductionInStagesStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (Q : ParabolicPair P.zeroLevi), HasParabolicInductionInStages.{u, v, w} P Q

end Langlands.RealReductive
