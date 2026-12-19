import Langlands.Endoscopy.Weighted.CentralizerArrangementReduction
import Langlands.Endoscopy.Weighted.TwistedCocharacterFormProof
import Langlands.Endoscopy.Weighted.TwistedRootDatumProof
import Langlands.Endoscopy.Weighted.CentralizerRootDatumProof
import Langlands.Endoscopy.Weighted.CentralizerCentralDirectionProof
import Langlands.Endoscopy.Weighted.CentralizerOrthogonalityProof

/-!
# The root arrangements of the centralizer descent

Waldspurger, *À propos du lemme fondamental pondéré tordu* (2009), §4.3, pp. 142–143: the root
systems of `G̃` (relative to `A_M̃`) and of the connected centralizer `D` (relative to `A_R`) in
one Euclidean space. The proof applies `centralizerArrangement_of_inputs` to the proofs of the
five propositions of `CentralizerArrangementInputs`.
-/

namespace Langlands.Endoscopy.Weighted

universe u v w w'

/-- **The root arrangements of `G̃` and of the connected centralizer** (Waldspurger §4.3,
pp. 142–143): every Levi subgroup `L` of the connected centralizer of a prime-to-`p` point has a
`CentralizerArrangement`. -/
theorem centralizerArrangement : CentralizerArrangementStatement.{u, v, w, w'} :=
  centralizerArrangement_of_inputs twistedCocharacterFormStatement twistedRootDatum
    centralizerRootDatum centralizerCentralDirection centralizerOrthogonality

end Langlands.Endoscopy.Weighted
