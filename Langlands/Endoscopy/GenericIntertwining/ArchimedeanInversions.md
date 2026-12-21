# Contraction along the reversed roots

For a lift \(w\) from \(P\) to \(Q\), let \(s\) be its inverse transport
on split Lie algebras and let \(H_Q\) be the regular element defining
the positive roots of \(Q\). The set `WeylLift.inversions` consists of
the positive roots \(\alpha\) of \(P\) for which
\(\alpha(sH_Q)<0\). It is finite as a subset of the positive roots.

`contracts_of_inversions` concerns an element \(n\) of the opposite
radical of \(P\) of the form \(\dot w^{-1} u^{-1}\dot w\), with \(u\)
in the radical of \(Q\). It proves
\[
  \exp(tH)n\exp(-tH)\longrightarrow 1 \qquad (t\longrightarrow+\infty)
\]
whenever \(\alpha(H)>0\) for every inversion. There is no sign condition
on the other positive roots. The statement is about any such representative
and does not assert that one exists in each quotient class.

## Proof

This is a consequence of the exponential chart and root basis of
`ParabolicNilradicalExpChart` and `ParabolicRootTrace`. In the coordinates
of `nilradicalRootBasis`, conjugating the exponential of \(X\) by
\(\exp(tH)\) multiplies a logarithmic coordinate of weight \(\beta\)
by \(e^{t\beta(H)}\). `split_coord` computes this diagonal action using
`ad_splitPartExp_of_mem_rootSpace`. Equivariance of the chart under Levi
conjugation and the homeomorphism to the finite coordinate space reduce
convergence to zero to a scalar limit. For a nonzero coordinate this
limit holds exactly when \(\beta(H)<0\), since otherwise its absolute
value never decreases for \(t\geq 0\). This gives
`tendsto_splitFlow_exp_iff` and the transfer of contraction between
directions in `tendsto_splitFlow_mono`.

The direction \(-H_Q\) contracts \(u^{-1}\) in the target radical.
`splitFlow_conj` transports that contraction to \(n\) in direction
\(-sH_Q\). In the opposite radical of \(P\) the weights are
\(\beta=-\alpha\) with \(\alpha\) positive. Thus \(\beta(-sH_Q)<0\)
implies that \(\alpha\) is an inversion. The assumed inequalities imply
\(\beta(H)<0\) for all these weights, so the transfer result applies.
