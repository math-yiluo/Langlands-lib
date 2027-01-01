# Spectral bounds for two twisted Jacquet traces

`TraceImage.Separation.opposedExponents` proves `OpposedExponents`.
For a proper Levi chart \(Q\) it supplies a second chart \(R\) with the
same Levi map and twisting origin, together with a point \(z\) of the Levi
center. Both choices work simultaneously for every tempered twisted pair
whose underlying representation is irreducible.

The intermediate result `ordinaryExponents` applies `contractingReduction`
to `contractingCharts`. The latter uses the two signs of the same
cocharacter so that \(z\) contracts for \(Q\) and \(z^{-1}\) contracts for
\(R\). The ordinary constituent bound on the first side gives either
a tempered factor or scalar action of \(z\) with norm strictly less than
one. On the second side the scalar for \(z^{-1}\) has norm at most one.
Its inverse, the scalar for \(z\), therefore has norm at least one.

Apply `constituentReduction` to these ordinary bounds. The decomposition
of a finite-length twisted Jacquet trace into irreducible contributions
places tempered factors in the tempered trace span. A factor with scalar
action contributes to the corresponding central spectral subspace on
distributions. Thus the first trace lies in the sum of the tempered span
and the contracting spectral subspace, while the second trace has only
the noncontracting spectrum for the same central translation.
