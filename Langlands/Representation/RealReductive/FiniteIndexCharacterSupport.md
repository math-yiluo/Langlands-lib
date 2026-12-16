# Support of a finite-index induced character

`HasFiniteIndexModel U π σ` means that a linear isometry equivalence intertwines
σ with the Hilbert action induced from π on a normal finite-index subgroup U.
It packages the coordinate model in `FiniteIndexHilbertInduction`.

`HasFiniteIndexModel.trace_zero` applies to any integration subgroup and test
with a trace in the sense of `HasTraceOn`. If the test vanishes on U, the trace
vanishes. Indeed, pass through the intertwiner and use
`conjugateCompressionTraceSum_finiteIndexInducedAction` to sum diagonal blocks.
The block at the identity coset is zero for the action of a group element
outside U by the explicit coordinate formula. Normality puts all conjugates
of such an element outside U. Moving each continuous linear compression
inside the integral thus gives a zero integrand, including on U by the test
hypothesis.

`RealReductiveGroup.regularCharacter_eq_zero_off_finiteIndexModel` assumes
that the zero group is the entire group, its split Lie algebra is zero, and
U is open. The complement of U is then open. On its intersection with the
regular set, the preceding trace result gives equality of the character and
zero against all supported tests. `eqOn_of_fullSlice_test_integrals` and
continuity give pointwise vanishing there, with the character evaluated via
`fullSliceEquiv`.
