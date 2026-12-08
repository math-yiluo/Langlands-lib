# Cancellation on the image of a compact-picture inclusion

`MeromorphicFamily.precompFixedChart` precomposes a numerator by an
intertwiner whose compact chart is fixed as the exponents vary. The chart
of the composite uses the same fixed map on the input. The denominator
and the entire dependence of chart evaluations are inherited.

`exists_regularQuotient_of_hyperplaneProduct` implements a global
presentation using the right-inverse step in Mœglin–Waldspurger,
§I.8, p. 634. The numerator of \(A_3\) has image in the injective
inclusion \(E\) at all parameters and reaches all of that image at \(s\).
The identity \(A_5=A_6\circ A_3\) on the common regular locus is assumed
in cleared form at every parameter. The denominator of \(A_5\) is
nonzero at \(s\), and the denominator of \(A_6\) is \(bd\), with \(b\)
a product of affine hyperplane forms through \(s\) and \(d\) entire
and nonzero at \(s\).

The source and target exponent maps of the quotient family are
continuous. The exponent-zero induction included by \(E\) is admissible,
and each block of the intermediate and final ambient inductions is
admissible. The result gives a presentation with denominator \(d\)
satisfying the cleared identity with \(A_6\circ E\) at every parameter.

The proof transports all spaces to exponent zero. Injectivity and the
fixed chart of \(E\) give a fixed left inverse to its transported map.
Postcomposing the transported \(A_3\) numerator by that inverse gives a
weakly entire compact-equivariant map surjective at \(s\). For any
fixed input to the quotient, the compact right-inverse lemma lifts that
input after multiplication by an entire scalar \(\delta\) with
\(\delta(s)\ne0\). Its lift is a finite sum of fixed vectors with entire
coefficients. Inserting that lift into the cleared identity gives
scalar divisibility by \(b\) at each compact chart evaluation, with an
auxiliary multiplier \(\delta\) times the denominator of \(A_5\).
`MeromorphicFamily.exists_dividedNumerator` assembles the divided
evaluations into one intertwining numerator. [Article](https://www.numdam.org/articles/10.24033/asens.1595/)
