# The positive-depth simple-character step of split-type existence

`positiveDepthCharacterStep` proves `PositiveDepthCharacterStepStatement` with
independent universes for the field and the two representation carriers. Given
a simple character in an irreducible smooth representation at positive depth,
it gives a contained split type of unequal positive level or a contained simple
character of strictly smaller normalized depth.

The proof applies `positiveDepthCharacterStepReduction` with the simple-character
restriction theorem and the four inputs proved by `positiveDepthCharacterPropagation_of_finiteIndex`,
`nonfundamentalDerivedCharacter`, `nonsplitDerivedCharacter` and
`coarseChainCharacter`. Restriction supplies the trace-twisted character on
`H^m`. The two derived-stratum lowering cases produce the smaller-depth
character. In the split fundamental case with the required coprimality, the
trace-twisted character defines the split type. When the gcd is larger than one,
transfer to the coarse chain gives a character at the same normalized depth
and a strictly smaller integer index. Propagation puts that character in the
representation and the induction in the reduction applies at the smaller
index.

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact
open subgroups*, Annals of Mathematics Studies 129, 1993, positive-depth
case of (8.1.5), printed pp. 270–275 (PDF pp. 282–287),
`bushnell-kutzko-1993-admissible-dual-gln`.
