# Discrete-series parameter witnesses under equivalences of linear realizations

An isomorphism \(e:G\to H\) preserving the realization and dagger identifies the maximal
compact subgroups and the norm-one subgroups. The representation on \(H\) obtained by
pullback along \(e^{-1}\) uses the original Hilbert space. Thus agreement of the compact
orbit spans preserves compact finiteness. Transport of measure along the isomorphism of
norm-one subgroups preserves the \(L^p\) coefficient condition.

On connected groups with corresponding compact Cartan subalgebras, the split Lie
subspaces vanish and the norm-one subgroups are the whole groups. The slice test functions
then agree with smooth compactly supported functions. `fullSliceTestFunctionOfToUnitsEquiv`
pulls tests back by composition with \(e\), which is smooth in the exponential charts.
Change of variables on the norm-one group identifies the scalar character integral and each vector integral
defining the integrated operator. The original trace class operator therefore supplies the
transported trace identity. Continuity on the regular set follows from invariance of the
Weyl discriminant.

`isDiscreteSeriesOfParameter_toUnitsEquiv` combines these facts with transport of
Harish-Chandra parameters and the character formula in
`ReductiveRealizationDiscreteSeriesFormula`. It transports each witness of
`IsDiscreteSeriesOfParameter`, the predicate defined in `DiscreteSeriesParameter`.
