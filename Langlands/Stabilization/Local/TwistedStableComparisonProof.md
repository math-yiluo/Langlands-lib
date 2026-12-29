# Applying stable comparison to the measured construction

`twistedStableComparison` proves `TwistedStableComparisonStatement`.
First restrict `extended` back to the geometric subspace by the defining
identity of a linear extension. At each node uniqueness in
`twistedCentralStable` identifies the ordinary row with the one whose
support is bounded. `twistedStableHeight` puts every regular evaluation
in the geometric subspace and supplies its projected height fibre as a
carrying set. This gives the required bound for the extended row at
those evaluations.

The chart has the projected heights by `BottomAverage.Realizes`.
The last conclusion of `twistedStableHeight` therefore supplies the
finite set of heights needed by `StableSystem.stableComparison`. Apply
that theorem with the whole stable geometric subspace, the projected
ordinary theta row and the identity map on its already projected
codomain. The ordinary and stable link, compact support, chamber
vanishing, compact class and regular Fourier lemmas discharge the
general theorem premises. The remaining link, inductive and spectral
inputs are precisely those of `MeasuredComparison`.

For theta, the descent criterion identifies the stable lift as a
factorization. Surjectivity of the stable projection gives uniqueness.
For a geometric distribution the extension identity replaces every
ordinary entry by its measured value. `Construction.row_eval` converts
the dual-valued recursion to the scalar one. The descent criterion now
identifies the lifted value on each projected input with the original
subtraction.
