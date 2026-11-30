# Entrywise transport of parabolic induction support

`parabolicInductionSigmaEquiv` expresses the normalized induced intertwiner
on the smooth parabolic induction functor. The pointwise formula follows
from inverse precomposition on sections and coefficient transport.

`parabolicInductionSupport_mem_entrywise` proves preservation of every
support step for sections satisfying this pointwise formula, allowing
different coefficient representations on the two sides. Entrywise field
automorphisms fix permutation matrices and preserve both parabolics.
`OrderedDoubleCosets.support_of_eval_transport` then supplies the support
condition. This is the stability of the geometric filtration used in
Rogawski (1988), §8, Lemma 8.2.
