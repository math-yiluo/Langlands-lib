# Relative Haar modulus from a cyclic trace

`TraceModulusStatement` derives the relative Haar modulus used in orbital
scaling for AGIKMS (arXiv:2410.13504v3, Appendix D.3, pp. 183–184) from
an ambient trace pairing and square conjugacy.

Let $F$ be a characteristic zero nonarchimedean local field equipped with
a compatible nontrivial norm, $A$ a finite-dimensional normed $F$-algebra,
and $V$ a finite-dimensional ultrametric normed $F$-space. Take an additive
involution $\sigma$ on $A$ preserving one and reversing multiplication,
and a unit $b$ with $\sigma(b)=b$ or $\sigma(b)=-b$. Suppose an $F$-linear
trace $T:A\to F$ satisfies $T(ac)=T(ca)$ and $T(\sigma(a))=T(a)$, and
that $T(ac)=0$ for every $c$ implies $a=0$.

Let a second countable locally compact Hausdorff group $G$ with its Borel
structure act linearly on $V$. Assume a multiplicative topological
embedding $\rho:G\to A$ with image near one defined by $\sigma(z)bz=b$,
and a linear injection $i:V\to A$ with image defined by
$\sigma(v)b+bv=0$. Suppose $i(g\cdot y)\rho(g)=\rho(g)i(y)$.

If $x\in V$ is carried by $G$ to $t^2 x$ for every $t\in F^\times$,
then `OrbitModulus F G x` holds in degree the rank of

$$V\longrightarrow A,\qquad y\longmapsto i(x)i(y)-i(y)i(x).$$

That is, the ratio of the two Haar characters for conjugation, on the
stabilizer of $x$ and on $G$ respectively, can be realized as the
additive scaling character of $t$ raised to this rank. This assertion
leaves the construction of the square conjugators separate.
