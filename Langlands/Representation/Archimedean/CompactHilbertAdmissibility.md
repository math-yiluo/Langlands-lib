# Compact admissibility and recovery in a dense completion

Let a second-countable compact topological group act isometrically and jointly
continuously on a complete normed complex space. Suppose an algebraic
compact-finite admissible representation embeds equivariantly with dense image.
`compactIntertwinerMap_bijective` identifies every intertwiner from a continuous
finite-dimensional matrix representation to the completion with a unique
intertwiner to the original carrier. `CompactHilbertAdmissibilityStatement`
asserts admissibility of the completed action and identifies its compact-finite
vectors with the image of the original carrier.

The proof averages a linear map from a finite-dimensional matrix
representation by conjugation with probability Haar measure. The average is
an intertwiner and fixes intertwiners. On columns from the algebraic carrier,
all conjugate values lie in the image of a finite sum of original orbit spans.
This subspace is finite-dimensional and closed, so the average still takes
values in the carrier. For each test vector the average depends continuously
on the columns by joint continuity and integration over the compact group. The image of
the space of original intertwiners in the column space is finite-dimensional
by admissibility and therefore closed. Column density puts the average of
every map in that image, including each map fixed by averaging.

Surjectivity on intertwiners transfers the finite-dimensionality in the
definition of admissibility to the completion. For a compact-finite vector in
the completion, the orbit span carries a continuous matrix representation in
its chosen basis. Each coordinate is continuous by finite-dimensionality and
continuity of the orbit maps. Its inclusion is an intertwiner, so it lifts to
the original carrier and gives a preimage for the original vector. Equivariance
ensures that all images of original vectors are compact-finite.

`compactFiniteEquiv_of_dense` identifies the compact-finite parts of two
jointly continuous Banach representations under a continuous equivariant
injection with dense image and admissible source. For columns from the source,
form the average in the source Banach space and commute the injection with
the integral. The same closed-image argument lifts compact intertwiners.
An equivariant injection reflects finite-dimensionality of the orbit span,
so each recovered preimage belongs to the source compact-finite part.

These are consequences of probability Haar averaging on a compact group and
the finite-dimensional intertwiner criterion for admissibility. The Banach
comparison applies to a compact section model and its Hilbert realization.
