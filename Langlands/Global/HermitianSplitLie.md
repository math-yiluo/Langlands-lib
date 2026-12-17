# Scalar and skew coordinates of the split order Lie lattice

Let $B$ be a nonzero finite dimensional rational algebra with involution
$\sigma$ and full stable order $\Lambda$. The submodule `frameSkewLattice`
consists of the elements of $\Lambda$ skew for $\sigma$. It is a full
lattice in the rational skew space by `inf_restrictScalars_fg_span`.

Let $a$ be an invertible symmetric element with adjoint $\tau$, so that
$\sigma(x)a=a\tau(x)$. Suppose $M>0$ and $W=Ma^{-1}\Lambda$ is stable
under $\tau$ with $WW\subseteq 2W$. Assume that the associated order
$\Gamma$ of `HermitianSplitOrder` is full and stable for $\tau$.
For each $N>0$, `IsEvenFrameLattice.lieEquiv` gives the integral isomorphism
$$
\mathbb Z\times (\Lambda\cap B^{\sigma=-1})\longrightarrow
N\Gamma\cap\mathfrak{gu}(B,\tau),\qquad
(n,y)\longmapsto N(n+Ma^{-1}y).
$$
Here `weightedFrameSkew` is the term $Ma^{-1}y$. Its skewness follows
by multiplying the equation by $a$ and using the adjoint identity.
Every skew element of $W$ belongs to $\Gamma$, since its skew difference
is twice itself. The scalar and skew parts are unique by applying $\tau$
and adding, then cancelling the nonzero factors.

For surjectivity, divide by $N$ and take $x\in\Gamma$ with $x+\tau(x)$
rational scalar. By `skew_part_mem`, $z=(x-\tau(x))/2$ belongs to $W$.
Then $z$ belongs to $\Gamma$ and $x-z$ is a rational scalar in $\Gamma$.
The scalar is integral by the following order test. Multiplying an order
basis vector by a finite adelic scalar in $N\widehat\Gamma$ and taking its
own coordinate shows that this scalar belongs to `frameScalarLevel`,
namely $N\widehat{\mathbb Z}$. The converse follows by scalar stability
of the completed order. At level one the rational assertion follows by
intersection with $\mathbb Q$. Finally write $az=My$ and use the adjoint
identity to obtain $\sigma(y)=-y$.
