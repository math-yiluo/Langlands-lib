# Cuspidal form classes and the band completion in canonical quotient L²

`Langlands.Automorphic.DiscreteHeckeIsolation.HasCanonicalRealizationCompletion`
packages two realizations of a cuspidal operator realization of
\(\mathrm{GL}_{r+1}\) over a number field. The first is an injective linear
map from the form space to canonical quotient \(L^2\). Its range is dense
in `cuspidalRealizationClosure`, and it intertwines the action at every
finite place. The second is a linear isometry from the Hilbert
completion for the supplied band form onto `cuspidalRealizationClosure`.
It intertwines the reconstructed adelic action with the canonical right
action, using the adelic general linear chart.

`exists_canonicalRealizationCompletion` constructs these maps assuming
positive descent to the canonical split component
(`RealizationSummand.HasPositiveDescent` for `canonicalTorus` and
`canonicalComponent`). This is an internal comparison of the
form, completion and quotient realizations. The mathematical inputs are
the band completion comparison in `RealizationSummandCompletion` and the
change of quotient and measure implemented by `canonicalL2Equiv`.

Lean composes the form-class map and the band completion embedding with
the inclusion into positive-quotient \(L^2\) and then
`canonicalL2Equiv`. Uniqueness of the \(L^2\) class of a continuous form
(`GeneralLinearCuspidalMultiplicityOne.isGeneralLinearFormClass_unique`)
identifies the set of canonical form classes with the range of the
composite form-class map. The positive-quotient completion has range the
closure of the corresponding form-class range. The composite inclusion
is an isometry from the closed cuspidal subspace, so it carries this
closure to the closure of the composite range.

The finite-place equivariance first uses the positive-quotient
equivariance for the adelic element supported at that place. The adelic
chart identifies that element with the actual place inclusion of the
inverse matrix chart. The adelic equivariance of the completion
embedding follows from equivariance on the positive quotient and
`canonicalL2Equiv_rightAction`. The canonical split component supplies
the split torus, centrality and injectivity data for both constructions.
