# Rational polarized actions of prime-local Harris tuples

For a prime-local Harris tuple on a nonempty generic base, the rational
extension of the order action is faithful. The prescribed positive relative
dimension makes the rational endomorphism algebra nontrivial, and the source
algebra is simple.

The localized Rosati equation, applied to the involute of an order basis
element, maps through `homPToHom0` to the rational involution equation.
Both sides are rational linear maps in the algebra element. Equality on
`Dat.ratBasis` gives equality on the whole algebra.

`PolarizationNumerator` records the natural number prime to \(p\) and
the genuine polarization supplied by the localized polarization condition.
Its rational image is the corresponding natural multiple of the localized
map. Homogeneity in this multiple gives `toGenericPolarizedAction` with
the same abelian scheme and the same dual witnesses. On the generic
restriction, `genericDeterminantCondition_iff` supplies the normalized
rational determinant condition at the conjugate CM map.

This is the rationalization of the polarized action in Kottwitz,
*Points on some Shimura varieties over finite fields*, §5, pp. 389–390.
