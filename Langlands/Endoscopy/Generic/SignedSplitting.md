# Fixed and moving coordinates for the signed twist

Let $L/K$ be a finite extension in characteristic zero and let $\sigma$
be a $K$-automorphism of $L$ with $\sigma^2=1$. Write $S$ for the signed
adjoint on matrices of size $n+1$, and $P$ for strict upper projection.
The infinitesimal action of signed inverse transpose is $-S$. Define

* `signedFixed` as $T=\ker(S+1)$,
* `signedMovingUpper` as $X=\ker(S-1)\cap\ker(P-1)$,
* `signedMovingLower` as $Y=\ker(S-1)\cap\ker P$.

`SignedSplittingStatement` says that addition gives a $K$-linear
equivalence $i:(X\times Y)\times T\to M_{n+1}(L)$. In these coordinates
$-S$ acts by $(-x,-y,t)$ and $P$ acts by $(x,0,q(t))$ for a linear map
$q$ on $T$. The opposite unit shift has coordinates $(0,0,z)$ for some
$z\in T$. Moreover $\dim_K X\le\dim_K Y$.

The splitting combines the commuting projections from the signed adjoint
and `SignedShiftStatement`. The dimension inequality uses commutation with
transpose from `SignedTraceStatement`. It supplies the nonnegative dimension
difference used in `ExponentialFiltrationStatement`.
