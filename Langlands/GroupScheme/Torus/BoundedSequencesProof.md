# Division of orders up to a bounded remainder

`boundedSequences_properties` proves `BoundedSequencesStatement`.
Integral sequences have bound $1$. Given a bound $b$ for the $n$-th powers,
$\max(1,b)$ bounds the original sequence because $v(z)\le v(z)^n$ whenever
$v(z)\ge 1$ and $n>0$.

For the unit assertion, fix a uniformizer $\pi$. In `divideOrder`, write
$x=u\pi^k$ with $k\in\mathbb Z$ and $u$ an integral unit, using
`IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible`.
Write $k=nq+r$ by Euclidean division with $0\le r<n$, allowing $k<0$.
Take $y=\pi^q$. Then $v(x/y^n)=v(\pi)^r\le 1$ and
$v(y^n/x)\le v(\pi)^{-n}$ by monotonicity of the powers of $v(\pi)\le 1$.

Apply this calculation separately to the coordinates of a unit sequence.
Each chosen $y$ is nonzero, so the choices form a unit sequence with
pointwise inverse. The two bounds depend only on $n$ and $\pi$.
