# Regularization of central measures on the maximal compact subgroup

`Langlands.RealReductive.regularizedMeasureExistence` proves
`RegularizedMeasureExistenceStatement R`. Assume `R.IsConnectedRealPoints`, connectedness
of `G` and `R.zeroGroup = ⊤`. For an adapted orthonormal basis, suppose a continuous
central `K`-finite density on `K` has zero trace on irreducibles away from one Casimir
value. The theorem produces a smooth, compactly supported, bi-`K`-finite function in
any prescribed neighborhood of `K`. The two integrated operators
have the same trace on each admissible representation of finite length.

## Proof

Choose the Borel measurable structure on the top subgroup of `G` locally. This gives a
common choice for `kFiniteMultiplier` and `traceAdditivity`. Applying
`regularizedMeasureFromMultiplier` with these inputs yields the conclusion for each
Haar measure on `R.zeroGroup`. The reduction transports that measure using the assumed
identity `R.zeroGroup = ⊤`, so the local choice introduces no hypothesis on `G`.

In the reduction, normalization of the multiplier at the prescribed Casimir value
preserves the possibly nonzero traces. At every other value the trace already vanishes.
The Cartan tube bound controls the support, and `hasTraceOn_top_of_hasFiniteLength`
extends the trace calculation from irreducibles to finite length.

## Sources

J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291
(1991), §3, pp. 610–611, Proposition 4, gives the regularization of a measure on `K`.
The multiplier theorem for test functions and the support estimate are in J. Arthur,
*A Paley–Wiener theorem for real reductive groups*, Acta Math. 150 (1983), Theorem
III.4.2 and Corollary III.4.3, pp. 86–88. The Lean reduction specializes the spectral
condition to a single Casimir value.
