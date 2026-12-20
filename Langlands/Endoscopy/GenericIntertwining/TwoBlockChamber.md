# The two-block exchange as a chamber identity

`TwoBlock.chamber_of_coefficient` applies the right half-plane hypothesis `TwoBlockCoefficientStatement` to the operators on a two-block shape $(k,N-k)$ with $0<k<N$. This is the specialization step in the proof of AGIKMS v3, Lemma 2.2.1 (§2.2, p. 39) in the $p$-adic setting.

The blocks are irreducible and tempered. Take a nonzero inducing Whittaker functional, its transport by the inverse of `tensorReindex`, and two Jacquet families for these data and the same self-dual measure. For any `BlockLine.Operators` presentation $X$ of the exchange, the theorem gives both the chamber equation for the signed integral and the comparison
\[
 \frac{P_{01}(q^{-1})}{D_{01}(q^{-1})}\,
 \Omega'_0(R_0 f)=\Omega_0(f)
\]
on induced vectors, using `BlockModels.source` in each model. Here $P_{01}$ and $D_{01}$ are the original and dual pair polynomials of $X$. The scalar `TwoBlock.residualRatio` is `blockRatio` at the only crossing $(0,1)$. The comparison retains it without imposing block matching.

The swap has just the inversion $(0,1)$. Thus the dual polynomial at this pair meets the local coefficient hypothesis by `X.dual`. The bound for this one difference is exactly the chamber bound, and the singleton product of `pairGamma` is `TwoBlock.gamma`. This proves `ChamberEquation`. Applying `ChamberEquation.scaled` and reducing the singleton product again gives `ValueEquation` with the displayed scalar.
