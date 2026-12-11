import Langlands.Representation.NormalizedIntertwining.SpehDiscretePairResidueReduction
import Langlands.Representation.NormalizedIntertwining.SpehDiscretePairOffPoleHolomorphyProof
import Langlands.Representation.NormalizedIntertwining.SpehDiscretePairResidueImageProof
import Langlands.Representation.NormalizedIntertwining.SpehDiscretePairResidueHomVanishingProof

/-!
# The vanishing residue of MW Lemma I.6.2 (i)

Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.6.2, proof of (i), printed pp. 619–621:
the residue along the polar hyperplane of the normalized intertwining operator of a Speh block
and a square-integrable block vanishes, under the induction hypothesis
`SpehDiscretePairHolomorphicBelow`. The theorem `spehDiscretePairResidue` proves
`SpehDiscretePairResidueStatement` by `spehDiscretePairResidue_of_inputs` from the off-pole
holomorphy, the factorization of the residue through `d × d' × J(δ, -a, 0)` and the vanishing of
the intertwining maps into that representation. See the paired Markdown.
-/

namespace Langlands.NormalizedIntertwining

universe uF uV

/-- MW §I.6.2, proof of (i), pp. 619–621: the residue of the normalized intertwining operator of
a Speh block of `δ` and a square-integrable block `δ'` along its polar hyperplane vanishes. -/
theorem spehDiscretePairResidue : SpehDiscretePairResidueStatement.{uF, uV} :=
  spehDiscretePairResidue_of_inputs spehDiscretePairOffPoleHolomorphy
    spehDiscretePairResidueImage spehDiscretePairResidueHomVanishing

end Langlands.NormalizedIntertwining
