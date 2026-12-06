# Restriction of the Harris basic trace expansion to centrally covariant bi-finite tests

`HarrisBiFiniteBasicTraceExpansionDataStatement` asks for the expansion data
in `HarrisBasicTraceExpansionDataStatement` with the trace identity required
on fully centrally covariant bi-finite tests. The tempered terms, scalar actions
of the enveloping centre, and `BasicTraceFamily` data have the same conditions.
`harrisBasicTraceExpansionData_of_biFinite` proves that these data satisfy
the identity for every left-finite Harris test.

The central character is continuous by the scalar action on a nonzero vector
in the representation being expanded. Given a left-finite test, central
averaging gives a fully centrally covariant left-finite test with the same
integrated operator in the inverse-central-character spectrum. Right
convolution then gives a bi-finite test \(f'\) with the same traces in that
spectrum. Bi-finiteness implies left finiteness by taking the right element
in a two-sided translate to be the identity.

For any `BasicTraceFamily` in the expansion, the imaginary constituents have
the inverse central character. The traces of \(f\) and \(f'\) agree on each of
them, so the two entire trace functions of the family agree on the imaginary
parameter space. Applying `eq_zero_of_differentiable_of_imaginary_off_finite`
to their difference, with empty exceptional set, gives equality at every
complex parameter. The same test substitution preserves the original
representation's trace and all isolated tempered traces. It therefore
preserves the full expansion and leaves the constituent and scalar-action
conditions in force.

The restriction matches the bi-finiteness requirement of the test space
used by Clozel and Delorme, *Le théorème de Paley-Wiener invariant pour les
groupes de Lie réductifs. II*, in the introduction and Théorème 1, printed
pp. 194–195. The implication uses the imaginary trace and entire dependence
fields of the Library's `BasicTraceFamily`.
