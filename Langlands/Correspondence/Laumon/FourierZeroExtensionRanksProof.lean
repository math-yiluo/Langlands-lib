import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FourierZeroExtensionReductionProof
import Langlands.Correspondence.Laumon.InfinityMonodromyProperties
import Langlands.Correspondence.Laumon.PerverseLisseOpenProof
import Langlands.Correspondence.Laumon.ZeroExtensionPullbackProof
import Langlands.Correspondence.Laumon.LisseMonodromyRankProof
import Langlands.Correspondence.Laumon.FourierLineFinitePointsProof
import Langlands.Correspondence.Laumon.LocalTermsProof
import Langlands.Correspondence.Laumon.ZeroExtensionLocalTermsProof
import Langlands.Correspondence.Laumon.ZeroExtensionPerverseProof
import Langlands.Correspondence.Laumon.TameZeroSwanProof
import Langlands.Correspondence.Laumon.InfinitySlopeBaseChangeProof
import Langlands.Correspondence.Laumon.FourierLocalRankProof
import Langlands.Correspondence.Laumon.FourierLissityAtFinitePointsProof

/-!
# The lissity and ranks of the transform of an extension by zero

This file proves `FourierZeroExtensionRanksStatement`, Laumon 1987, Corollaire (2.3.1.3), p. 159,
for `K = j_!F[1]`. It applies the reduction `fourierZeroExtensionRanks_of_inputs` to the
Library's proofs of its eleven inputs.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- `InfinitySlopeBaseChangeStatement` implies `FourierZeroExtensionInfinitySlopeBaseChangeStatement`,
which asserts the same equality under the extra hypothesis `ringChar k₁ ≠ ℓ`. -/
theorem fourierZeroExtensionInfinitySlopeBaseChange_of_infinitySlopeBaseChange
    (h : InfinitySlopeBaseChangeStatement.{u}) :
    FourierZeroExtensionInfinitySlopeBaseChangeStatement.{u} :=
  fun k _ _ ℓ _ _ k₁ _ _ _ _ K n μ => h k ℓ k₁ K n μ

/-- **The transform of `j_!F[1]`**: lissity and ranks of `FTψ(j_!F[1])[-1]` for a lisse sheaf
`F` on `𝔾_m` (Laumon 1987, Corollaire (2.3.1.3), p. 159). -/
theorem fourierZeroExtensionRanks : FourierZeroExtensionRanksStatement.{u} :=
  fourierZeroExtensionRanks_of_inputs localTermsStatement zeroExtensionLocalTerms fourierLocalRank
    fourierLissityAtFinitePoints zeroExtensionPerverse perverseLisseOpen
    zeroExtensionPullback lisseMonodromyRank
    (fourierZeroExtensionInfinitySlopeBaseChange_of_infinitySlopeBaseChange infinitySlopeBaseChange) tameZeroSwan
    fourierLineFinitePoints

end Langlands.Henniart.Laumon
