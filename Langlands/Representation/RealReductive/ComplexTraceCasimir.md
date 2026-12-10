# The Casimir of the complexified trace form

`traceCasimir` is the central Casimir for `complexTraceForm`, the complexification of the real trace form of the group. In any complex basis of the Lie algebra it is the sum of the enveloping products of basis vectors with their trace-dual vectors.

Nondegeneracy follows from the strict positivity of the real part of the trace form on a nonzero vector paired with its conjugate dagger. Invariance follows by complex linearity from `complexTraceForm_lie_left` for a real first bracket input. These facts give centrality by `LieCasimir.centralCasimir`.

The invariant trace normalization is that used for the Casimir computation in Knapp, *Representation Theory of Semisimple Groups* (1986), §VIII.3 and Lemma 12.28, printed p. 463.
