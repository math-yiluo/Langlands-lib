import Langlands.Covering.BrylinskiDeligne.SplitK2CoverSteinbergBaseChange
import Langlands.Covering.BrylinskiDeligne.PinnedSteinbergRootBaseChange
import Langlands.Covering.BrylinskiDeligne.SplitK2CoverRootSubgroupInjective
import Langlands.Covering.BrylinskiDeligne.SplitK2CoverUniquenessProof
import Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergPresentationProof
import Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergUniversalProof
import Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergKernelSymbolProof

/-! # Existence of changes of field of covers of split groups by K₂

Under Steinberg's field condition on the source field `k`, every cover of a split group by `K₂`
over `k` presented by `SteinbergTorusCover` has a change of field `SteinbergTorusCover.FieldChange`
to every such cover over `K` attached to the base-changed data. The theorem applies
`SteinbergBaseChange.fieldChangeExists_of` to the Library proofs of the seven statements it
takes as hypotheses.
-/

universe u v w

namespace Langlands.Covering.BrylinskiDeligne.SplitK2Cover

/-- **Change of field of covers by `K₂`.** Under `SteinbergFieldCondition q`, every cover `S`
over `k` has a change of field to every cover `SK` over `K` for the base-changed data. -/
theorem SteinbergTorusCover.fieldChangeExists :
    SteinbergTorusCover.FieldChangeExistsStatement.{u, v, w} :=
  SteinbergBaseChange.fieldChangeExists_of pinnedSteinbergRootBaseChange.{u}
    rootSubgroupInjective.{u} steinbergTorusCoverUnique.{u, v, u}
    steinbergTorusCoverUnique.{u, u, w} pinnedFullSteinbergPresentation.{u}
    pinnedFullSteinbergUniversal.{u, u} pinnedFullSteinbergKernelSymbol.{u}

end Langlands.Covering.BrylinskiDeligne.SplitK2Cover
