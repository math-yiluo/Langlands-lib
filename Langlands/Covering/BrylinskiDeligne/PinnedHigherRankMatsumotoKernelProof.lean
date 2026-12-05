import Langlands.Covering.BrylinskiDeligne.PinnedMatsumotoKernelFromExtension
import Langlands.Covering.BrylinskiDeligne.PinnedHigherRankSteinbergUniversalProof
import Langlands.Covering.BrylinskiDeligne.PinnedHigherRankSteinbergPresentationProof
import Langlands.Covering.BrylinskiDeligne.PinnedHigherRankMatsumotoExtensionProof

/-!
# Matsumoto's kernel theorem for pinned groups of rank at least two

`pinnedHigherRankMatsumotoKernel` proves `PinnedHigherRankMatsumotoKernelStatement`
(Matsumoto 1969, Corollary 5.11, in rank at least two over an infinite field).
-/

namespace Langlands.Covering.BrylinskiDeligne

universe u

/-- Matsumoto's kernel theorem: over an infinite field, for a pinned split simply connected
group with indecomposable Cartan matrix of rank at least two, the symbol map onto the kernel
of the pinned Steinberg projection is an isomorphism from `SymplecticSteinbergK2 k` in
symplectic type and from Milnor's `K₂(k)` otherwise. -/
theorem pinnedHigherRankMatsumotoKernel : PinnedHigherRankMatsumotoKernelStatement.{u} :=
  pinnedHigherRankMatsumotoKernel_of_extension pinnedHigherRankSteinbergUniversal.{u, u}
    pinnedHigherRankSteinbergPresentation.{u} pinnedHigherRankMatsumotoExtension.{u, u}

end Langlands.Covering.BrylinskiDeligne
