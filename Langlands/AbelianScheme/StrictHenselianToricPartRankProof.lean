import Langlands.AbelianScheme.StrictHenselianToricPartRankReduction
import Langlands.AbelianScheme.StrictHenselianToricKernelAugmentationProof

/-! # The rank form of the inclusion of the toric part (SGA 7 IX 2.4, (2.4.6)) -/

universe u

namespace Langlands.AbelianScheme

/-- The rank form of the inclusion (2.4.6) of SGA 7 I, Exposé IX, Théorème 2.4 a): if a split
torus of rank `μ` embeds in the geometric special fibre of the Néron model of an abelian variety
over the fraction field of a strictly Henselian discrete valuation ring, then `μ` is at most the
dimension of the intersection of the fixed part `V` of the rational `ℓ`-adic Tate module with
the augmentation submodule `I_U` of the monodromy representation. -/
theorem strictHenselianToricPartRank : StrictHenselianToricPartRankStatement.{u} :=
  strictHenselianToricPartRankReduction strictHenselianToricKernelAugmentation

end Langlands.AbelianScheme
