# Continuing differential identities of Eisenstein families

Module `Langlands.Global.AdelicEisensteinDifferentialContinuation`.
`eisensteinDifferentialContinuation` proves `EisensteinDifferentialContinuationStatement`,
using `EisensteinMeromorphicContinuationStatement`. Fix a pointwise Eisenstein continuation
and complex linear coordinates for its parameter. If a finite linear combination of fixed
enveloping operators with entire scalar coefficients annihilates the family on a nonempty
open parameter set, then it annihilates every smooth value on the pointwise holomorphy
domain. The theorem also gives a smooth rational representative of each value there.

Evaluation on the adelic group determines a smooth rational function. On each chart where
a local Fréchet representative is meromorphic, fixed differential evaluations are continuous
linear forms on its uniform-growth space. They give local meromorphic data for the same
scalar differential evaluations of the pointwise family. Gluing the finite combination
with its entire coefficients gives a scalar family on a common dense open holomorphy set.
Scalar meromorphic uniqueness propagates zero from the given open set to this dense open set.

At every point of the pointwise holomorphy domain,
`exists_local_weaklyHolomorphic_eisensteinContinuation` identifies the family locally
with a weakly holomorphic family in a single uniform-growth space. The same differential
evaluations are continuous there. They extend the zero identity from the dense open set
to the point in question. Injectivity of evaluation proves the identity in the smooth
rational function space.

The Fréchet continuation input is Bernstein–Lapid, *On the meromorphic continuation of
Eisenstein series* (2024), Theorem 2.3 and the corollary in §8.6. The finite differential
identity is used for the varying infinitesimal character in Delorme, *On the spectral
theorem of Langlands* (2023), §4, (4.6).
