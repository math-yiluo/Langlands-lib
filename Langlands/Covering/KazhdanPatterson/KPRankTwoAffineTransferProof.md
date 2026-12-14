# Local transfer where the power has nonzero slope

`kpRankTwoAffineTransfer` proves [the affine case](KPRankTwoAffineTransfer.md) of rank-two orbital transfer. It constructs a single linear Schwartz–Bruhat function that works on a neighborhood of the prescribed invariant pair, including when that pair has repeated eigenvalues. The orbital identity is imposed wherever the power is regular semisimple.

## Localizing the two factors

Write $q=(a,d)$ for the parameters of $x$, let $D=a^2-d=\det x$, and write $A,B$ for the top row of the $n$-th power of the companion representative. At the center of the neighborhood $D\ne 0$. When $d=0$ the slope $B=na^{n-1}$ is nonzero. Thus in either case of the hypothesis the slope is nonzero at the center. Since $n$ is even, $a=0$ would force $B=0$.

By [the Weyl factor calculation](KPRankTwoSlopeWeyl.md) and [the trace symbol formula](KPRankTwoTraceSymbol.md), for regular powers we have

$$
  \Delta(x^n)=c(q)\Delta(x),\qquad u(x)=s(q),\qquad
  c(q)=|B^2D/D^n|_F^{1/2},\qquad s(q)=(-D,2a)_F.
$$

The valuation is locally constant at nonzero elements, as is the quadratic symbol in two nonzero arguments. The proof of `local_data` therefore gives a neighborhood with nonzero slope where $c$ and $s$ may be taken constant. Choose a compact clopen neighborhood $V$ inside it.

## Test function and support

Let $\varphi$ be the anti-genuine projection of the given covering test. This finite weighted average is locally constant and vanishes outside the inverse image of the projection $C$ of the original closed support. The latter projection is compact. With $\iota$ denoting coefficient inclusion, put

$$
  S(x)=\iota(s)\,\mathrm{kpNthPowerLift}(x),\qquad
  f(x)=\mathbf{1}_{V}(q(x))\, c\,\varphi(S(x)).
$$

Here $s$ is included as an $n$-th root of unity. `continuous_kpNthPowerLift` gives continuity of $S$ everywhere, so $f$ is locally constant. On the specified regular powers in $V$, $S(x)$ agrees with the twisted star map since the twist is zero.

For compactness, `compact_bound` uses the power expansion to recover $x$ from $(q,y)=(q(x),x^n)$ as

$$
  B^{-1}(y-AI)+aI.
$$

This formula is continuous on $V\times C$. Intersect its compact matrix image with the closed condition that the $n$-th power belongs to the matrix image of $C$. Every matrix left is invertible because its positive power is invertible. The embedding of the general linear group into matrices then gives a compact bound in the group containing every point where $f$ can be nonzero.

## Orbital integrals

The resulting pointwise identity $\Delta(x^n)\varphi(x^*)=\Delta(x)f(x)$ holds for every conjugate of each eligible $x$ since trace and determinant are conjugation invariant. The lemma `orbital` localizes the argument of `kpHeckeIntegralIdentity_of_pointwise` to this one fiber of the parameters. Conjugation covariance of the star map and invariance of the Weyl factors give equality of the weighted integrands on representatives of the centralizer quotient. Integration proves the identity for every regular right-invariant quotient measure in the statement.
