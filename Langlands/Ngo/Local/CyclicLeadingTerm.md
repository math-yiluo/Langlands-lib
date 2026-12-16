# Leading terms of a tame cyclic norm

Let $X$ be a finite free abelian group, $s$ an endomorphism with $s^n=1$
for a positive integer $n$, and $\zeta$ a primitive $n$th root of unity in
a field $K$. On $X$ put

$$
N=\sum_{i=0}^{n-1}s^i,\qquad W=-\sum_{i=0}^{n-1} i s^i.
$$

These are `cyclicSum` and `cyclicWeight`. To see their origin, take a
uniformizer $u$ with generator acting by $u\mapsto\zeta u$. In the orbit
product of a monomial $u^y$ for $y\in X^*=\operatorname{Hom}(X,\mathbb Z)$,
the $i$th factor on $x$ is $(\zeta^i u)^{y(s^{-i}x)}$. Reindexing by
$-i$ modulo $n$ gives valuation $y(Nx)$ and leading coefficient
$\zeta^{y(Wx)}$. This motivates the following lattice calculation for
the local torus quotient.

`CyclicLeadingTermStatement` gives four assertions.

1. $Nx=0$ exactly when some positive multiple of $x$ belongs to $(s-1)X$.
2. The valuation $v=yN$ is invariant, and the leading coefficient
   $a(x)=\zeta^{y(Wx)}$ satisfies $a(sx)=\zeta^{v(x)}a(x)$.
3. The two conditions $yN=0$ and $\zeta^{y(Wx)}=1$ for $x\in\ker N$
   hold together exactly for $y=d\circ(s-1)$ with $d\in X^*$.
4. Given $v\in X^*$ and $a\colon X\to K^\times$ satisfying the two
   equivariance laws of part 2, there exists $y\in X^*$ with $yN=v$ and
   $\zeta^{y(Wx)}=a(x)$ on $\ker N$.

In particular the last comparison retains the restriction to characters
whose classes in $X/(s-1)X$ are torsion. Its ambiguity in the leading
coefficient is an invariant character trivial on those classes.
