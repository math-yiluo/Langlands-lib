# Fourier inversion for the proper traces

`properTrace` proves [ProperTraceStatement](ProperTrace.md). Fix a finite
proper family with `ProperInputs`, a slice, levels, a finite set of finite
places, a family of distinct labels and a compact adelic test $f$. Assemble
the proper terms once at a reference label $s$. For a regular pair $i$,
write $Z_{i,j}(p)$ for their compression selected at label $j$ and
frequency $p$. Write $X_i$ for the corresponding `fibreOp` at $s$, using
`Slice.measure` and `splitTest` at height zero. Then

$$
\int \operatorname{tr} Z_{i,s}(p)\,dp=\operatorname{tr} X_i,\qquad
\int \mathrm{mwSum}(p)\,dp=\sum_i c_i\operatorname{tr} X_i.
$$

Only the inducing Levis need canonical discrete trace estimates.

## From the Levi estimates to inversion

1. For each inducing Levi apply `InducingParabolic.inducingTrace` to its
   canonical discrete trace estimate. Transport the count on the induced
   representation by `characterSpectrum` for the character of the datum.
   The geometric twist preserves the positive split centre. By `Datum.theta_lift`
   it fixes each lifted height. The character is trivial there by `Datum.fixed`.
   Thus `inducedSlice` gives triviality of the twisted induced action on these
   lifts.
2. `properEstimates` chooses a compact open level of left invariance of the
   test. `CountedDiscreteSpectrum.rows` uses the distinctness of the selected
   labels and compactness of the outside level. `EllipticRows.traceNormEstimate`
   gives trace class at every frequency and an almost everywhere bound on
   the trace norm by an integrable function for each label. The integrals of
   these majorants are summable over $j$. `TraceNormEstimate.absolute` and
   `traceNormBounds` therefore give integrable traces with
   $\sum_j\int |\operatorname{tr} Z_{i,j}(p)|\,dp<\infty$.
3. `Slice.fourierRegular_of_adelicSmooth` gives Fourier regularity of the
   compact test. In `invertBlock`, `Slice.integrated_eq` identifies the
   frequency operators with height twists. Choose a Hilbert basis of the
   selected span, which is separable by separability of the induced space.
   `sliceTraceClass` uses the majorant in this basis to prove trace class
   on the zero fibre and summability of the absolute diagonal integrals.
   These are the inputs to `FourierInput.integral_trace`, which interchanges
   integration and the countable diagonal sum.
   `invertProper` applies this argument to an individual proper pair.
4. `properRemainderIdentification`, using `properCoefficient` and
   `standardAtZero`, identifies the realized terms with the MW sum for any
   permitted transfer and standard return maps. `selected_terms` identifies
   the selection at the reference label with the one used to assemble the
   terms. `integral_weighted_sum` commutes the finite weighted sum and the
   integral, retaining each regular pair's coefficient.

## Weight and source convention

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.5.1, pp. 1204–1206, describe the transfer, the standard intertwiner at
zero and the Fourier coefficient at $X=0$. The estimates above justify
the integration for the selected proper terms. The display on p. 1205
prints the normalizer order $w(M)=|N_{G(F)}(M)/M(F)|$ as a multiplier.
The Library uses the reciprocal given by the [Weyl count](ProperCoefficientProof.md).
For a representative $u$ of the class at $M$, the weight is

$$
c_i=w(M)^{-1}\left|\det(u-1\mid\mathfrak a_M/\mathfrak a_G)\right|^{-1}.
$$

`NormalizedDiscrete.Datum` incorporates the separate inverse central
determinant of p. 1206 in the test.
