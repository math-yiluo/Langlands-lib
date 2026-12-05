import Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergKernelSymbolReduction
import Langlands.Covering.BrylinskiDeligne.PinnedRankOneSteinbergProof
import Langlands.Covering.BrylinskiDeligne.PinnedHigherRankSteinbergUniversalProof
import Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergUniversalProof
import Langlands.Covering.BrylinskiDeligne.PinnedHigherRankMatsumotoKernelProof

/-!
# The kernel symbol of the full pinned Steinberg group

This module proves `PinnedFullSteinbergKernelSymbolStatement`: for a split simply connected
group with a pinning, a Chevalley model and a Weyl-invariant quadratic form `Q` on the
cocharacters, over any field, there is a homomorphism from the kernel of the full Steinberg
projection to Milnor `K₂` sending the torus defect `d_α(a, b)` to `{a, b} ^ Q(α^∨)`.

The theorem applies the reduction `PinnedFullSteinbergKernelSymbol.pinnedFullSteinbergKernelSymbol_of`
to the proofs of the rank-one Steinberg statement, Matsumoto's kernel theorem and universality in
rank at least two, and universality of the full Steinberg projection.
-/

universe u

namespace Langlands.Covering.BrylinskiDeligne

/-- The kernel symbol of the full pinned Steinberg group. -/
theorem pinnedFullSteinbergKernelSymbol : PinnedFullSteinbergKernelSymbolStatement.{u} :=
  PinnedFullSteinbergKernelSymbol.pinnedFullSteinbergKernelSymbol_of
    pinnedRankOneSteinberg.{u, u}
    pinnedHigherRankMatsumotoKernel.{u}
    pinnedHigherRankSteinbergUniversal.{u, u}
    pinnedFullSteinbergUniversal.{u, u}

end Langlands.Covering.BrylinskiDeligne
