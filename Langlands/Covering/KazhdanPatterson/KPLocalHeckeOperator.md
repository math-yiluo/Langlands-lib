# Local Hecke action on the KP quotient

`kpLocalHeckeOperator` integrates the local test function against right translations
through a homomorphism to the adelic cover. It uses `RestrictedTensor.heckeOperator`
for the continuous linear maps underlying the isometries `kpL2RightTranslate`.
Here the local group is second countable with a Haar measure and the local orbits
in the automorphic Hilbert space are assumed continuous.

The local operator commutes with orthogonal projection to any complete invariant
subspace. This follows by moving the projection inside the Bochner integral and
applying equivariance pointwise. The operator for the normalized indicator of a
compact open subgroup $U$ acts as the identity on $U$-fixed vectors, by integration
of a constant over $U$ with the normalizing measure factor.

`IsKPL2RightTranslationIsotypic.heckeOperator_scalar` transfers a scalar $z$ for
a Hecke corner element $f$ on the $U$-fixed vectors of a smooth representation
to the $U$-fixed vectors of its entire isotypic subspace. This is a local step
in weighting the discrete trace by Hecke eigenvalues. Write $e$ for the normalized
indicator. On the smooth representation one has $fe=f$, and $e$ maps into fixed
vectors, so $f$ and $ze$ act identically. By `heckeOperator_occurrence` their
operators agree on the image of every algebraic intertwiner. The kernel of the
difference of their bounded operators contains the closed span of those images,
which contains the isotypic subspace by definition. Applying the averaging identity
on fixed vectors finishes the proof. The argument allows arbitrary multiplicity.
