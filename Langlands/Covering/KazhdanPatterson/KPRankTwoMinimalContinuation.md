# Unitary constant terms of minimal Eisenstein series

`MinimalContinuation` describes a meromorphic continuation of a single
Eisenstein series from the minimal standard parabolic. Its domain contains
the whole imaginary axis and the function agrees with the series on a
convergence chamber.

`MinimalContinuation.unitaryTerms` assumes square-integrable inducing data,
a closed matrix realization, a maximal Iwasawa compact with maximal compact
intersections with the standard Levis, and the indicated root presentation.
It gives `UnitaryTerms` at every imaginary parameter.

Fix any standard target parabolic. In the standard Bruhat formula every
source index is contained in the inducing index. Minimality forces equality,
so all summands are full-source summands. Continue those summands with
`eisensteinFullSourceBruhatContinuation` and the constant term with
`eisensteinImaginaryConstantTerm`. The Bruhat formula identifies the two
expressions in a common convergence chamber. Pointwise meromorphic uniqueness
then identifies them on the imaginary axis. The sum is meromorphic on the
common domain of the summands, or on the whole space if the sum is empty.
Finally, `exists_unitaryExponentDecomposition_fullSource_of_continuation`
gives a decomposition of that sum into components with purely imaginary
normalized labels. Enumerating the finite label set gives the required form
of `UnitaryTerms`.
