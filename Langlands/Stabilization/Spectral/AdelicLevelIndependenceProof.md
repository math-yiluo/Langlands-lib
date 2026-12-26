# Independence with the unit outside the displayed places

`adelicLevelIndependence` proves `AdelicLevelIndependenceStatement`, the
finite-family separation on adelic tests used in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. II, X.5.4, printed
p. 1213. All characters use the rational-origin convention of X.5.1, printed
p. 1204, and full left Haar measure. The omitted factors are unscaled compact
open indicators as in `AdelicUnitTest`.

Let \(E\) be the span of the given characters as functions on the full space
of compact-finite adelic tests. The family is finite, so \(E\) is finite
dimensional. By `adelicUnitTest` there is a threshold beyond which the tests
with the omitted indicators detect every element of \(E\). In particular, a
linear relation on those tests gives a linear combination in \(E\) which
vanishes everywhere. The global independence theorem
`adelicCharacterIndependence`, obtained by weak integration and
`finiteRankSeparation`, forces every coefficient to be zero. The threshold
depends on the family, independently of the coefficients of the relation.
