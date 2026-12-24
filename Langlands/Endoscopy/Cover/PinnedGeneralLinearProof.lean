import Langlands.Endoscopy.Cover.PinnedDualRealization
import Langlands.Endoscopy.Cover.PinnedGeneralLinear

/-! # The split general linear group and its rank-one pinned realization -/

namespace Langlands.Endoscopy.Cover.PinnedGeneralLinear

open Langlands.GroupScheme.GeneralLinear DiagonalPinning TransferFactor

universe u w

/-- The split model with the trivial Weil section works in every matrix size. -/
theorem isPinnedRealization (F : Type u) [Field F] (r : ℕ) (B : (rootDatumULift ℂ r).Base)
    (W : Type w) [Group W] [TopologicalSpace W] (q : W →ₜ* (F ≃ₐ[F] F)) :
    IsPinnedRealization (pairing F r B) (base F r B) q (matrixLGroup r W)
      (dualGroup F r B W).torusEmbedding (dualGroup F r B W).rootEmbedding (fun _ => 1) :=
  (isPinnedWeilSection F r B W q).isPinnedRealization

/-- For `GL₂`, both the simple root element at one and the unique simple lift
of the nontrivial reflection are nonidentity matrices. -/
theorem rankOne : RankOneStatement.{u, w} :=
  rankOne_of_inputs PinnedDualGroup.centralizer PinnedDualGroup.roots
    PinnedDualGroup.simpleTitsExists PinnedDualGroup.simpleTitsUnique PinnedDualGroup.braid
    PinnedDualGroup.continuity PinnedDualGroup.weilSection

end Langlands.Endoscopy.Cover.PinnedGeneralLinear
