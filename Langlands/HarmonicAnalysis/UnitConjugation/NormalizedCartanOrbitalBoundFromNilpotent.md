# Normalized Cartan orbital bounds from nilpotent homogeneity and spanning

`normalizedCartanOrbitalBoundFromNilpotent` proves
`NormalizedCartanOrbitalBoundFromNilpotentStatement`. Finite-dimensional nilpotent
orbital spanning and the square-dilation homogeneity of nilpotent orbital distributions
imply the full `NormalizedCartanOrbitalBoundStatement`. This is the bound on the regular
part of a fixed Cartan, for each test and fixed compatible quotient measure. The field
and the algebra have independent universes.

The proof inducts on the dimension of the semisimple algebra. Work first in the
intersection of a fixed Cartan and the trace orthogonal of the center. A nonzero
parameter there cannot be a central translate of a nilpotent, since the Cartan is
reduced and its intersection with the center orthogonal contains no nonzero central
element. The local bound by semisimple descent applies at every such point, using the
induction hypothesis in its smaller centralizer. A finite subcover gives uniform bounds
on compact sets away from zero, in particular on closed annuli.

For the bound near zero, use the regular orbital distributions on the fixed quotient.
Regular stabilizers agree along the Cartan. Dilation by the square of a uniformizer
acts on these distributions by the inverse dilation of their tests, with no measure
change. The normalization scales with degree equal to the dimension of the algebra
minus its Lie algebra rank. This degree dominates the nilpotent orbit degrees. The
finite-test germ expansion therefore propagates annulus bounds toward zero. A given
compact set is bounded using its near-zero part, its compact part away from zero, and
the single evaluation at zero if that parameter is regular.

Finally `cartanBoundFromCenterOrthogonal` uses compact control of the Cartan parameters
that can meet the test support. The central projections of those parameters are compact.
A nonnegative test majorizes all their translated tests, so the compact center-orthogonal
bound gives the desired full Cartan bound.

The resulting bound is the associative-algebra case stated in Harish-Chandra,
*Harmonic Analysis on Reductive p-adic Groups*, Part VI §1, Theorem 13, pp. 63–64.
The germ and slice steps follow Robert E. Kottwitz, *Harmonic analysis on reductive
p-adic groups and Lie algebras*, Clay Mathematics Proceedings 4 (2005), §§17.2 and
17.5–17.11, pp. 460–464. The nilpotent inputs are the homogeneity and spanning
properties in Harish-Chandra, *Admissible invariant distributions on reductive p-adic
groups* (notes by DeBacker and Sally, 1999), §§3.1–3.2, Lemmas 3.2–3.3, pp. 17–22.
