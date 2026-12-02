import Langlands.AlgebraicGeometry.PointTopology.SchemeFiniteProducts
import Langlands.AlgebraicGeometry.PointTopology.SchemePullbackProofs
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.Topology.Category.TopCat.Limits.Pullbacks

/-! # Finite limits of topologized relative scheme points -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.PointTopology

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
  [TopologicalSpace S] [IsTopologicalRing S] [IsLocalRing S] [IsOpenUnits S]

/-- The canonical point homeomorphism shows that the point functor preserves pullbacks. -/
instance schemePointTopCatPreservesPullbacks :
    PreservesLimitsOfShape WalkingCospan (schemePointTopCatFunctor R S) := by
  let F := schemePointTopCatFunctor R S
  have h {X Y Z : Over (Spec (.of R))} (f : X ⟶ Z) (g : Y ⟶ Z) :
      PreservesLimit (cospan f g) F := by
    apply preservesLimit_of_preserves_limit_cone (pullbackIsPullback f g)
    refine (isLimitMapConePullbackConeEquiv F (pullback.condition (f := f) (g := g))).symm ?_
    let e := schemePullbackPointHomeomorph R S
      (PullbackCone.mk (pullback.fst f g) (pullback.snd f g) pullback.condition)
      (pullbackIsPullback f g)
    refine IsLimit.ofIsoLimit (TopCat.pullbackConeIsLimit (F.map f) (F.map g))
      (PullbackCone.ext (TopCat.isoOfHomeo e) ?_ ?_).symm
    all_goals
      apply TopCat.ext
      intro p
      rfl
  refine ⟨fun {K} => ?_⟩
  let := h (K.map WalkingCospan.Hom.inl) (K.map WalkingCospan.Hom.inr)
  exact preservesLimit_of_iso_diagram F (diagramIsoCospan K).symm

/-- Relative points with their canonical topology preserve finite limits. -/
instance schemePointTopCatPreservesFiniteLimits :
    PreservesFiniteLimits (schemePointTopCatFunctor R S) := by
  let := preservesLimitsOfShape_pempty_of_preservesTerminal (schemePointTopCatFunctor R S)
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks _

end Langlands.AlgebraicGeometry.PointTopology
