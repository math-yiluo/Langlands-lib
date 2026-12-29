# Nonvanishing of transported unipotent orbital distributions

The ordinary component average in Arthur, *A stable trace formula II.
Global descent formulas*, §1, pp. 11–16, uses the normalization of
orbital integrals in *A stable trace formula I. General expansions*,
§1, pp. 18–19, (1.4). This module derives a sufficient condition
for choosing a basis on which conjugation acts by permutations. It
allows complex orbital ratios, even before any compatible normalization.

Fix a tuple of components \(k\) of the descendant and assume
`RepresentativeRatios` on a list of local unipotent representatives.
For each orbital label in the unipotent block, the identity belongs
to its semisimple class. Taking its preimage under the Jordan part
map gives a unipotent representative. Height correction allows passage
to the given lists by conjugation in the height domain. This yields a
`UnipotentLift` with exactly the specified label.

Unipotent points of one central orbit are conjugate, since translating
a unipotent conjugate by the central torus preserves unipotence only
for the identity translation. For two lifts of one label, move the
first quotient measure to the point of the second. The two measures
there are positive real multiples of one another. Evaluation on a
test where the orbital distribution is nonzero shows that the quotient
of their complex ratios has positive real part.

Transport a measure by a lift \(g\) of a local component and choose
the corresponding orbital label \(b\). For the source label \(i\)
and ratios \(r_i,r_b\), change of variables gives
\[
 E_i(t)=\frac{r_b}{r_i}E_b(f)
\]
when \(t\) is the pullback of \(f\). `PositiveTranslates` requires
such a relation with some nonzero scalar for each lift, with positive
real part required only if \(b=i\). The preceding calculation supplies
it for all orbital labels.

Assume ordinary germ transport and closure of the tests under
pullback. For any coordinate satisfying `PositiveTranslates`, suppose
its transport vanishes. Lift each descendant test to a matching
ambient germ. Evaluating on the component mean gives a zero linear
combination of the unipotent distributions. The lifts used in the
mean can be replaced by fixed ones by inner invariance. Use the
original label and scalar one at the identity component. Its total
coefficient has strictly positive real part, contrary to linear
independence. Only the component group needs to be finite here.

Thus `conjugateLines_of_ratios` obtains `ConjugateLines` from the
representative ratios, closure of tests and `PositiveTranslates` on
the remaining **nonorbital** unipotent coordinates. The normalization
criterion in `ConjugateLines` then applies to the full basis.
