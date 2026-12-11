# Diagonal Haar measure for the two trace formulas

`similitudeDiagonalHaarComparison` proves `SimilitudeDiagonalHaarComparison`
for the two supplied trace normalizations. This is the change of measure on
positive scalars in the compact quotient comparison. Labesse, *Fonctions
élémentaires et lemme fondamental pour le changement de base stable*, §6,
pp. 528–529, compares the ordinary and twisted traces with a scalar factor.
Clozel, *The fundamental lemma for stable base change*, §6.3, p. 294, uses
quotients by the centres and a split archimedean place in the trace comparison.
The measure identity follows from the actual scalar coordinate and Haar
disintegration used in the Library.

The diagonal exponential is a continuous group equivalence from the additive
real line. The inverse reads the positive scalar's normalized character log
and divides by the number-field degree. Thus the pushforward of Lebesgue
measure is Haar, and uniqueness compares it to `positiveHaarMeasure` with a
positive scalar. The power map is multiplication by the cyclic degree in
exponential coordinates. `Real.map_volume_mul_left` gives the inverse degree
factor. The final equality substitutes the two positive Haar rescalings and
cancels the nonzero decomposition constants.
