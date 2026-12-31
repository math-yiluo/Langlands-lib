# A compact highest-weight test for irreducibility

`VoganLieResolution.PrincipalSeriesHighestTest` records a split Cartan in
the complexified compact Lie algebra, a linear form \(\delta\), a real-regular
direction \(Y\) and a direction \(Z\) for which each root negative at \(Y\)
is nonpositive at \(Z\). All orderings use real parts. This internal
construction packages the two comparisons in `VoganHighestEvaluation` for
use with a single compact-picture evaluation on different subrepresentations.
It allows \(Z\) to be singular.

`Accepts` requires the implication
\[
\operatorname{Re}\delta(Z)\le\operatorname{Re}\mu(Z)
\quad\Longrightarrow\quad
\operatorname{Re}\mu(Y)\le\operatorname{Re}\delta(Y).
\]
`HasVector` asks for a highest vector in the Harish-Chandra space for the
compact Lie action and the ordering given by \(Y\), with a weight satisfying
this implication.

The `isIrreducible` criterion assumes a connected group and a nonzero unitary
Hilbert representation with a `CharacterEvaluation` for a minimal parabolic
pair. The infinitesimal covariance of evaluation with respect to \(\delta\)
is an explicit hypothesis. So is `HasVector` for every nonzero Hilbert
representation in the same universe equipped with an isometric intertwining
embedding into the given representation.

For a nontrivial proper closed invariant subspace the orthogonal complement
is also nonzero and invariant. Apply the hypothesis to each inclusion.
The induced maps on Harish-Chandra spaces preserve the two highest vectors
and their weights. By `VoganCompactEvaluation` evaluation separates cyclic
compact Lie submodules. Thus `IsHighest.proportional` puts both vectors on
one line, contradicting the zero intersection of the orthogonal subspaces.
