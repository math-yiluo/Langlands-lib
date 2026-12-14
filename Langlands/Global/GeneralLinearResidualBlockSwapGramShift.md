# Shifting the two-block Gram integral to the imaginary axis

`HasBlockSwapGramShift f M cond σ` records a bounded contour continuation, vanishing of the residue when `cond` fails, and the weighted shift in the coordinate for one relative simple root. For any smooth compactly supported source and target and any real target direction, let $W$ be `blockSwapContourWeight`. For every $a>σ$ both integrals converge absolutely and
$$
\int_{\mathbb R}\overline{(Wf)(a+2\pi ix)}\,dx
=\int_{\mathbb R}\overline{(WM)(2\pi ix)}\,dx
+\overline{W(1)R},
$$
where $R$ is `rightHalfPlanePoleNumerator M 1`. A true pole condition permits a nonzero residue but does not force one.

`IsBoundedContourContinuation.gramLine_shift` derives the formula from `verticalLineIntegral_shift_of_quotient` using the change of variables in `Langlands.Analysis.GramCoordinate`. For integrability apply `blockSwapContourWeight_uniform_decay` with exponent two on each individual line. The continuation is bounded on each of them and agrees with the original function on the right line. The residue vanishing follows from `HasRightHalfPlanePoleProfile.numerator_one_eq_zero`.

`exists_blockSwapCompactLeviPairingOnLine_gramShift` applies the result to the compact Levi pairing for a section of a unitary central character pair and a cuspidal target test. It assumes the pole profile of the intertwining operator and pointwise quotient continuations of the standard integrals. The first input yields a common bounded contour continuation by `exists_blockSwapCompactLeviPairingOnLine_boundedContour`. The second transfers to the compact pairing by `blockSwapCompactLeviPairingOnLine_hasRightQuotientContinuation`.
