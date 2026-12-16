# A singularity test on the original Levi Cartan

Let $C$ be a real Cartan root triple with compact inverse Cayley Cartan $k$
and distinguished inverse root $b$. The parabolic pair has the split part
of the original Cartan. For a form $p$ on the compact Cartan $B$ of the
norm-one Levi, `IsRegularOnNegativeCorootRoots` requires nonzero pairing
with the restriction to $B$ of each original Cartan root in
`negativeCorootRoots`. The restriction is tested as a linear form even
when it is not a Levi root.

## Why the test suffices

The root-string argument `singular_eq_or_exp_half_period_neg` applies on
any compact Cartan of an inner type group. Suppose $b$ is singular and
all roots orthogonal to it are regular. Write $N$ for its normalized
coroot generator. A singular root $\gamma$ with $\exp\gamma(\pi N)=1$
has even coroot evaluation $2n$. Negate the root if necessary to make
$n\geq 0$. At $n=0$ regularity on orthogonal roots gives a contradiction.
At positive $n$, if $\gamma\ne b$, the positive pairing implies that
$\gamma-b$ is a root by
`isCartanRoot_sub_of_rootPairing_pos_of_isEllipticCartan`. This root is
singular with evaluation $2(n-1)$. Induction would give $\gamma-b=b$,
contradicting reducedness. Thus only $\pm b$ can be singular with positive
sign. All other singular roots have negative sign by the full coroot period.

`rootPairing_wallParameterLift_eq` uses symmetry of both pairings and
`rootPairing_wallLeviForm` applied with the lift in the second slot. Hence
testing the lift against a compact root is the same as testing $p$ against
the restriction of the corresponding original root. For regular $p$,
`isSingularOnlyAt_wallParameterLift_iff` combines this identity, the
root-string argument and regularity on the orthogonal roots. In the reverse
comparison the distinguished pair has positive sign, so no negative root
can give zero pairing if the lift has only that singular pair.

## Application to induction

For a connected ambient group the test on a connected discrete-series
parameter, together with the eigenvalue `corootParitySign` on a nonzero
vector, implies `HasOnePairWallSeries`. If the coroot element lies in the
ambient centre, all roots take value one there. The test is then vacuous
and the parity sign is minus one. Choose the Borel structure and Haar
measure and use `exists_connectedDiscreteSeriesParameter` to obtain the
parameter from the inducing discrete series itself. With
`IsConnectedRealPoints` the theorem
`hasCayleyDecomposition_of_central_corootSign` gives the transformed
orthogonal decomposition at exponent zero in this case.
