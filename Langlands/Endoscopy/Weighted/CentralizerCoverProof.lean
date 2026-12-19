import Langlands.Endoscopy.Weighted.CentralizerCoverReduction
import Langlands.GroupScheme.IntegralModel.SimplyConnectedCoverModelReduction
import Langlands.GroupScheme.Reductive.AffineSimplyConnectedCoverProof

/-! # The simply connected cover of the connected centralizer

Proof of `Langlands.Endoscopy.Weighted.CentralizerCoverStatement`
(Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343
(2009), §1.3 and §4.4), by composing two reductions with the existence of
simply connected central covers over an affine base
(`Langlands.GroupScheme.affineSimplyConnectedCentralCover`). -/

universe u v w

namespace Langlands.Endoscopy.Weighted

/-- Every Levi subgroup of the connected centralizer, with a reductive model of the
centralizer, admits the simply connected cover of the derived group with a reductive
model whose integral points are the preimage of the given ones, and the preimage of
the Levi subgroup in it (Waldspurger 2009, §1.3 and §4.4). -/
theorem centralizerCover : CentralizerCoverStatement.{u, v, w} :=
  centralizerCover_of_reductiveModelSimplyConnectedCover
    (Langlands.GroupScheme.reductiveModelSimplyConnectedCover_of_affineSimplyConnectedCentralCover
      Langlands.GroupScheme.affineSimplyConnectedCentralCover)

end Langlands.Endoscopy.Weighted
