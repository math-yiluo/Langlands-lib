# Matrix coordinates for the adelic block-swap integral

Let \(P\) and \(Q\) have block sizes \((a,b)\) and \((b,a)\) in
\(\mathrm{GL}_n\), with \(a+b=n\), and let \(w\) carry the blocks of \(P\)
to the corresponding blocks of \(Q\). Assume that the two radicals have
the respective two-block unipotent ranges. With the Iwasawa compact and
parameter twist of `intertwiningIntegral_blockSwap`, the integrand
`blockSwapMatrixIntegrand` at \(X\in M_{b,a}(\mathbb A_F)\) is
\(\phi_\lambda(w^{-1}u(X)g)\). Here \(u(X)\) is the inverse image of
\(X\) under `GeneralLinearBlockUnipotent.adelicCoordinates`, namely the
upper block unipotent matrix with off-diagonal block \(X\).

`intertwiningIntegral_blockSwap_matrix` expresses the block-swap
intertwining integral as the integral of this function over
\(M_{b,a}(\mathbb A_F)\) with `RankinSelbergGlobal.rectangleMeasure`.
The proof first applies `intertwiningIntegral_blockSwap` to integrate
over the full target radical. After identifying its subgroup functor
with the two-block functor, `rectangleMeasure_eq_map'` supplies the exact
pushforward of the target Haar under matrix coordinates. The change of
variables along the coordinate homeomorphism gives the integral formula.
Principal points correspond to entrywise principal matrices. The measure
therefore has covolume one for \(M_{b,a}(F)\) in
\(M_{b,a}(\mathbb A_F)\), as in `rectangleMeasure_rectDomain`.

This is the matrix-coordinate form of Mœglin and Waldspurger's
intertwining integral in *Spectral decomposition and Eisenstein series*,
§II.1.6, pp. 87–88, for the block exchange of *Le spectre résiduel de
GL(n)*, §I.1, p. 607. The coordinate change uses the intrinsic normalized
Haar of the two-block radical.
