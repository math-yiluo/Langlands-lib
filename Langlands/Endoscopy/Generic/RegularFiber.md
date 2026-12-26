# Relative openness of regular orbits in a matrix nilpotent cone

The lemma `regularFiber` provides, for a group of isometries acting on a
space of skew matrices, the two geometric hypotheses of
`HoweModelStatement` used in the Fourier germ argument of AGIKMS,
Appendix D: an invariant map whose fiber through zero is the nilpotent
cone, and relative openness of the orbits of maximal nilpotence index in
that cone. The proofs `evenOrbitOpen` and `unitaryOrbitOpen` specialize it
to the even special orthogonal and the quasi-split unitary Lie algebras.

## Setting

Let $F$ be a field with a Hausdorff ring topology. Let $E$ be a complete
nontrivially normed field of characteristic zero which is a finite
extension of $F$, and whose norm topology is the $F$-module topology. Let
$V$ be an $F$-linear subspace of the square matrices over $E$ on a finite
index set, with the subspace topology, and let $G$ be a subgroup of the
invertible matrices acting on $V$ by conjugation,
$g\cdot x=gxg^{-1}$.

Let $\sigma$ be a continuous involution of the matrix algebra with
$\sigma(1)=1$ and $\sigma(uv)=\sigma(v)\sigma(u)$, and let $b$ be an
invertible matrix with $\sigma(b)=\pm b$. The lemma assumes:

- every $x\in V$ satisfies the skew equation $\sigma(x)b+bx=0$;
- every invertible matrix $u$ in some neighborhood of $1$ with
  $\sigma(u)bu=b$ belongs to $G$;
- the matrix size is at most $n+2$, and every nilpotent $x\in V$
  satisfies $x^{n+1}=0$.

## Conclusion

There are $r$ and a continuous $G$-invariant map $\chi:V\to F^r$ with
$\chi^{-1}(\chi(0))$ equal to the set of nilpotent elements of $V$. For
every nilpotent $x\in V$ with $x^n\ne 0$, the set of nilpotent elements of
$V$ outside the orbit $G\cdot x$ is closed in $V$.

## Proof

The map $\chi$ is the one given by `nilpotentFiber`, the coordinates of the
lower coefficients of the characteristic polynomial. As the fiber of a
continuous map over a point of the Hausdorff space $F^r$, the nilpotent
cone $N$ is closed in $V$.

Fix a nilpotent $x$ with $x^n\ne 0$. The lemma shows that the complement
of $N\setminus G\cdot x$ is a neighborhood of each of its points $z$. If
$z$ is not nilpotent, the open complement of $N$ is such a neighborhood.
Otherwise $z=g\cdot x$ for some $g\in G$, and $z^n=gx^ng^{-1}\ne 0$, while
$z^{n+1}=0$ by hypothesis and $z$ satisfies the skew equation. So
`isometrySection` applies at $z$. It gives invertible matrices $a(y)$
tending to $1$ as $y\to z$ such that, for all matrices $y$ near $z$ with
$y^{n+1}=0$ and $\sigma(y)b+by=0$,

$$\sigma(a(y))\,b\,a(y)=b,\qquad y\,a(y)=a(y)\,z.$$

Since $a(y)\to 1$, the hypothesis on isometries near $1$ gives
$a(y)\in G$ for all $y$ near $z$. Restricting along the continuous
inclusion of $V$ in the matrices, every nilpotent $y\in V$ near $z$
satisfies $y^{n+1}=0$ and the skew equation, hence
$y=a(y)\,z\,a(y)^{-1}=(a(y)g)\cdot x$ lies in $G\cdot x$. So no point of
$N\setminus G\cdot x$ is near $z$.
