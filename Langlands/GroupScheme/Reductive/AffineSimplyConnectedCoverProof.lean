import Langlands.GroupScheme.Reductive.PinnedCoverComparisonLift
import Langlands.GroupScheme.Reductive.PinnedCoverFixedLift
import Langlands.GroupScheme.Reductive.SimplyConnectedCoverFromModels

/-! # Simply connected central covers over a general base -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- The simply connected cover models of pinned affine models with semisimple geometric
fibres, with their central isogenies and lifts of all comparisons. -/
def pinnedModelCoverFamily : ModelCoverFamily.{u} where
  cover M _ := M.scCover.group
  hom M _ := M.scCoverHom
  isReductive M _ := M.scCover.reductive
  isFibrewiseSimplyConnected M _ := M.scCover_isFibrewiseSimplyConnected
  isCentralIsogeny M hM := M.scCoverHom_isCentralIsogeny hM
  exists_lift M N hM hN _ f g e :=
    AffinePinnedModel.exists_iso_lift hM hN
      (fun f' g' d => AffinePinnedModel.hasLift_representative M N hM hN f' g' d)
      (fun g' f' d => AffinePinnedModel.hasLift_representative N M hN hM g' f' d) f g e

/-- **Existence of simply connected central covers** (B. Conrad, *Reductive group schemes*,
2014, Exercise 6.5.2(i)). -/
theorem affineSimplyConnectedCentralCover : AffineSimplyConnectedCentralCoverStatement.{u} :=
  pinnedModelCoverFamily.affineSimplyConnectedCentralCover

end Langlands.GroupScheme
