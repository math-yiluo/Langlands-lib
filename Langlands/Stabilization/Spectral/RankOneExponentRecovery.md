# Recovering chamber exponents from rank-one values

Let $E$ be a finite-dimensional real inner product space. Fix finite sets $N$ of vectors and $G$ of linear isometries of $E$ onto itself, a real continuous linear functional $h$ and a subspace $V$. A family $S$ attaches to each subspace $W$ a set of complex-valued real-linear forms on $E$. Only their restrictions to $W$ matter.

For a finite set $A$ of complex numbers, `IsRankOneExponentSystem` requires the following alternative whenever $f\in S(W)$ and $0\ne u\in W$ satisfy $\operatorname{Re} f(u)\ge 0$.

* Some $n\in N\cap W$ satisfies $\langle n,u\rangle\ne 0$ and $f(n)\in A$.
* Some $g\in G$ increases $h(u)$ strictly, with $h(gu)-h(u)\ge\|gu-u\|$, and there is $f'\in S(gW)$ with $f'(gx)=f(x)$ throughout $W$.

`RankOneExponentRecoveryStatement` asserts that there is a natural number $k$ depending only on the fixed data, such that for every $A$ and $S$ satisfying the alternative the restrictions to $V$ of all $f\in S(V)$ lie in a finite set of size at most $(|A|+1)^k$.

## Origin in chamber geometry

This is an internal finite-dimensional criterion motivated by the scalar exponents in `RelativeTruncationModes` and the polynomial counting problem in `MaximalExponentCount`. Suppose the directions on a face are unit inward normals to its walls and the real part of an exponent is strictly negative on the nonzero closed chamber. Then a test vector $u$ as above has negative component along some such normal $n$. In the rank-one decomposition $u=x+t n$ with $x$ in the wall, one has $t<0$. If a form on a second face with the same wall agrees there and has opposite value on its inward normal $m$, the map $x+t n\mapsto x-t m$ transports the form. The map extends to an orthogonal transformation of $E$. A functional positive on the normals can be scaled to be at least one on each of the finitely many normals. The increase is then at least $2|t|$, which bounds the distance moved. The first alternative permits the individual value $f(n)$ to be recorded when this transport is unavailable.

The criterion itself assumes only the displayed alternative. It supplies no bound for the set of exceptional rank-one values, and it does not control polynomial factors multiplying the exponentials. Its degree comes from finitely many possible evaluations needed to distinguish the restrictions. Along any sequence of allowed moves the total distance is bounded by telescoping the increases in $h$ on a sphere. Finiteness of the isometries then forces termination, since eventually every move must fix the limit.
