# Real polynomial equations for a subgroup

`R.polynomialHull H` imposes on the ambient units every real polynomial
equation that vanishes on the image of `H`. Multiplication preserves the
common zeros because left and right multiplication by fixed elements are
linear. One first fixes an element of the original subgroup and then an
element of the common zero set. Inversion is handled by substituting the
polynomial numerator of inversion from `WeylDiscriminantPolynomial` and
clearing the denominator with `TorusCentralizer.exists_polynomial_substitution`.
The denominator is the determinant of left multiplication, nonzero on units.

`R.polynomialEnvelope H` pulls this subgroup back to the original group.
If `H` is stable under the Cartan involution, its image is stable under the
algebra involution. Since the latter is linear, the same holds for the
polynomial hull. This gives `envelopeReductive`, the inherited linear
real reductive structure on the envelope.

More generally, `reductiveOfOpenEnvelope` constructs this structure on
any Cartan-stable subgroup open in the envelope. The polynomial hull is
contained in the original hull because every original equation vanishes
on `H`. The image of the envelope is the intersection of the polynomial
hull with the original group image, hence open relative to the polynomial
hull. This proves relative openness also for the smaller subgroup.

This construction derives from the polynomial realization in `Basic`.
It provides a way to realize the factors in the product used by
Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition (2000), proof of
II.5.4, printed p. 41.
