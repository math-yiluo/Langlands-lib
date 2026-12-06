# Smoothness of origin evaluation on the real Harris similitude group

`cmHarrisFullOriginValue` evaluates a global form on the tangent frame at the
ball origin in any translated ball chart. `cmHarrisFullOriginValue_local`
constructs smooth local extensions of this coefficient vector in real linear
coordinates on the ambient algebra.

For a fixed frame $t_0$ and a nearby frame $t$, the relative similitude
$b=t_0^{-1}t$ has positive multiplier. The smooth polynomial
`cmHarrisFullMatrixMultiplier` recovers the multiplier of a similitude from
the real part of a diagonal entry of $x\sigma_\infty(x)$ in the distinguished
factor. Rescaling the matrix of $b$ by the reciprocal positive square root of
its multiplier yields the matrix of its norm-one factor. The same formula
extends to ambient matrices on the open set where the polynomial is positive.

The frame identity `cmHarrisFullSectionAt_frame` expresses origin evaluation
in frame $t$ as the value of `harrisFramePullback` in frame $t_0$ at the
normalized matrix. The pullback is smooth on the open set of matrices whose
orbit point lies in the ball. Intersecting its preimage with the positive
multiplier locus gives the domain of the local extension.
