# Preserving the word sums under grouping

`kpOrdinaryFibre` proves `KPOrdinaryFibreStatement`. For each datum in `L`,
choose a matching index and an attached spectral system. At a place outside
the finite set where both identifications of Euler factors hold, the
quadratic formula $1-\operatorname{tr}(z)X+\det(z)X^2$ gives equality of
the Euler polynomials. The two systems therefore have the same Euler
polynomials almost everywhere. Apply `KPCommonLinearSpectrum.subsingleton`
to the inclusion of `L` into the isobaric data. The attachment hypothesis
on each original index gives the converse to the implication from an
inhabited `L` to a nonempty matching set.

Take the empty word to obtain summability of the original weights. For each
word the matching part sums to its value at the reference family times
the total matching weight, since each factor depends only on trace and
determinant. The same number is the sum on `L`, by the single-term formula
when inhabited and the empty sum otherwise. Splitting off the complementary
sum with `HasSum.hasSum_iff_compl` and recombining with `HasSum.sum` gives
the desired expansion. Enlarge the outside bounds by the trace norm of
the reference family. Membership in the complement excludes every further
match, giving the asserted fibre.
