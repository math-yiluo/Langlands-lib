# A cocharacter lift from a column of a 2-cocycle

Let $G$ be finite, $a$ an additive 2-cocycle in a $G$-module $A$,
$\sigma\in G$ and $u\in A$. Let $M$ be a lattice with action $\rho$ and
$p:A\times M\to B$ a biadditive evaluation. The formulas also apply to
arbitrary abelian $M$. Define
\[
  r(t)=a(t,\sigma)-tu,\qquad L(b)=\sum_{t\in G}p(r(t),\rho(t)b).
\]
The intended application has $A=E^\times$ in additive notation, $a$ a local
fundamental cocycle and $p$ the evaluation of cocharacters.

## Galois action

For a homomorphism $f:B\to B$ with
$f(p(z,y))=p(gz,\rho(g)y)$, `inertiaLift_diff` gives
\[
  L(b)-f(L(b))=\sum_t p(a(g,t),\rho(gt)(\rho(\sigma^{-1})b-b)).
\]
Indeed, the cocycle relation implies
$r(gt)-g r(t)=a(g,t\sigma)-a(g,t)$. Reindex the first copy of $L$ by
left multiplication by $g$, apply this identity and reindex the term in
$a(g,t\sigma)$ by right multiplication by $\sigma$. The order of subtraction
produces the [norm-zero cochain](../../Cohomology/Tate/NormZeroCocycle.md)
under evaluation for the lattice difference $\rho(\sigma^{-1})b-b$.
In particular the lift is fixed for an action in which $\sigma$ fixes $b$.

## Integrality

Take $H\leq G$ containing $\sigma$. Summing the cocycle relation over $H$
cancels the two terms on the right. Thus the column sum over $gH$ equals
$g\sum_{h\in H}r(h)$ and the sum over $H$ itself is $H$-fixed.
Suppose $H$ fixes $b$, $U\leq A$ is $G$-stable, $V\leq B$ and $p(U,M)$ is
contained in $V$. If $\sum_{h\in H}r(h)\in U$, then `inertiaLift_mem` gives
$L(b)\in V$. The proof groups the summands by left cosets of $H$ and uses
that the second argument of $p$ is constant on each coset. For an integral
torus this reduces the membership problem to a single unit condition. The
choice of $u$ satisfying that condition is separate.
