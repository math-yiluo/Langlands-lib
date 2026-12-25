# Comparing compact types and finite translate spans

`CompactTransfer.compactOrbits` proves `CompactOrbitsStatement`. It
justifies the use of ambient isotypic sums for the bounds defined by
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, IV.3.4–5, pp. 461 and 464.

## Restriction to the cyclic space

The allowed sum is a subrepresentation `U`. Each summand is the image
of an irreducible representation, so `U` is semisimple by the results on
images and sums in `CompactCoefficient.IsotypicSemisimplicityProof`.
If the vector lies in `U`, its entire cyclic space lies in `U`. Split
this inclusion over the complex group algebra using a complement of
its range. Composing the original intertwiners into `U` with the resulting
retraction shows that their projected images span the cyclic space.
Conversely the cyclic inclusion takes images of intertwiners to images
of intertwiners of the same types.

## Finiteness

Every image of a vector from an allowed type is a finite vector. The
finite vectors form a subrepresentation, so the entire sum consists of
finite vectors.

For the converse consider a finite-dimensional orbit span of functions
whose generating vector has continuous orbit at each point. This
continuity extends to every vector in the span by right translation
of the group variable and linearity. The evaluations span the algebraic
dual by `RealReductive.span_range_eval_eq_top`. Thus all coefficients
are continuous and `KFiniteDual.isSemisimpleModule` applies. Realize
each simple submodule in finite coordinates via `KFiniteDual.coordRep`.
The coordinate inclusion has simple image and is injective, and
`KFiniteDual.continuous_coordRep` gives continuity. Hence the sum
over all compact types contains the generating vector. Membership in
the supremum uses only finitely many types.

The two orbit maps for a test are pointwise continuous by the twisted
actions and continuity of the test. Unite the finite sets obtained on
the two sides, then take the finite union of their tagged images over
the components. Monotonicity of the type sums gives the required bounds.
