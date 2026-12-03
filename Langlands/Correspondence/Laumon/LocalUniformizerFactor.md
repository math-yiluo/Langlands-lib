# Factorization on a neighbourhood of a chosen uniformizer

Let \(t\) and \(f\) be functions defined on the same open neighbourhood
of a point with a discrete valuation ring as its local ring. If the germ
of \(t\) is a uniformizer and the germ of \(f\) is nonzero and noninvertible,
valuation factorization writes the latter as \(u t^m\) with \(m>0\) and
\(u\) a unit of the local ring.

The unit lifts to a unit on a smaller affine open. Equality of germs
then gives equality after restriction to an open neighbourhood, which
can again be chosen affine. Thus `exists_isAffineOpen_factor_uniformizer`
gives \(f|_V=u(t|_V)^m\) on an affine open \(V\) and keeps the original
choice of uniformizer.

On an affine open, a function in the prime of a point has nonunit
germ by localization. If the vanishing locus consists only of that
point and the stalk is a discrete valuation ring, the germ is nonzero.
Otherwise both the zero ideal and the maximal ideal of the stalk would
contract to the same prime containing the function, contradicting
injectivity of prime contraction for the localization.
