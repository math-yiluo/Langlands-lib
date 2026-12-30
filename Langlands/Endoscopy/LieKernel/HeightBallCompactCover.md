# Height ball volumes from summable weights on a compact cover

Let $H$ be a topological group with left Haar measure $dt$. Write $b$ for
a continuous nonnegative function on $H$ satisfying
$b(xy)\le b(x)+b(y)$ and $b(x^{-1})=b(x)$. Assume that a compact set
$C$ and points $p_i$ indexed by $I$ satisfy
$$
 H=\bigcup_{i\in I} p_i C,\qquad
 \sum_{i\in I}(1+b(p_i))^{-d}<\infty
$$
for a natural number $d$. The lemma `HeightBall.volume` gives a positive
constant $A$ with
$$
 dt\{t:b(t)\le N\}\le A(N+1)^d
 \quad (N\ge 0).
$$
The argument allows repeated points and overlapping translates. Its
application in `TorusHeightBallVolumeProof` takes the index set to be a
cocharacter lattice.

## Counting indices

Put $w_i=(1+b(p_i))^{-d}$. For $R>0$, `HeightBall.indices` takes
$s=\{i:w_i\ge 1/R^d\}$. Summability implies that $w_i$ tends to zero
along the cofinite filter, so $s$ is finite. It includes every $i$ with
$1+b(p_i)\le R$, and
$$
 |s|/R^d\le \sum_{i\in s} w_i\le P,\qquad
 P=\max\left(1,\sum_i w_i\right).
$$

## Covering a ball

Take an upper bound $M$ for $b$ on $C$ and set $L=1+\max(0,M)$. For
$t=p_i z$ with $z\in C$ and $b(t)\le N$, the assumptions on $b$ give
$$
 1+b(p_i)=1+b(tz^{-1})\le 1+N+M\le L(N+1).
$$
Thus the finite set above for $R=L(N+1)$ indexes a cover of this ball.
Each translate is the preimage of $C$ under multiplication on the left
by $p_i^{-1}$, so has the same finite measure as $C$. The proof bounds
the measure of the union in extended nonnegative reals before applying
monotonicity of `Measure.real`. Finite subadditivity gives the desired
bound with $A=\max(1,PL^d\,dt(C))$.
