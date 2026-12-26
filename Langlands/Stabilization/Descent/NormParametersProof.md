# A power argument for geometric finiteness

`normParametersFinite` proves [`NormParametersStatement`](NormParameters.md),
a geometric step in the finite correspondence of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VI.5.1, pp. 692–693. The proof uses
ordinary conjugacy in a maximal torus to bound twisted parameters.

## Two uses of the finite Weyl action

For a split pinning with torus $T$, the normalizer has finite image on
the character lattice by `splitTorusWeylImageFinite`. Normalizer elements
with the same image differ by a torus element by
`SplitPinning.exists_torus_mul_of_weylAction_eq`. Hence any element of
the normalizer has a positive power in $T$.

Also, the ordinary conjugates of a fixed $a\in T(K)$ lying in $T(K)$ form
a finite set. As in `Endoscopy.SimultaneousTransfer.NormClass`, for
$b=gag^{-1}$ in $T(K)$ the tori $gTg^{-1}$ and $T$ factor through the
neutral component of the centralizer of $b$. They are maximal in that
component. Conjugacy of maximal tori there gives an adjustment of $g$
into the normalizer, still taking $a$ to $b$. The proof of
`finite_conjugates` chooses one such normalizer element per $b$. Equal
Weyl actions imply equal $b$ since the torus is commutative.

## Twisted powers

Write $\beta=\operatorname{Int}(e)\circ\alpha$. The positive power of
$\alpha$ which is inner gives an inner power of $\beta$ by iterating
its inner translate, as in `Endoscopy.SimultaneousTransfer.AdjointPower`. The
pinning square implies that the conjugating element normalizes $T$.
The first observation gives $k>0$ and $u\in T(K)$ with
$\beta^k=\operatorname{Int}(u)$ on rational points.

If there are any parameters, choose $t$ and $x$ with
$x^{-1}te\alpha(x)=p$. For another such pair $s,y$, put $g=xy^{-1}$.
Then $g^{-1}t\beta(g)=s$. For the ordered product
$P_n(t)=t\beta(t)\cdots\beta^{n-1}(t)$, induction gives
$$
g^{-1}P_n(t)\beta^n(g)=P_n(s).
$$
In particular $P_k(s)u$ is conjugate to $P_k(t)u$ in the ordinary sense,
so the second observation gives finitely many choices for $P_k(s)u$.

The kernel property of the chart makes $\xi$ invariant under $\beta$ on
$T$, hence $\xi(P_k(s))=\xi(s)^k$. A fixed value of $P_k(s)u$ therefore
fixes $\xi(s)^k$. The endoscopic torus is split, and in split coordinates
each entry of $\xi(s)$ is among the roots of a polynomial $X^k-c$.
`finite_roots` uses `Polynomial.nthRootsFinset` in each of the finitely
many coordinates. Taking the finite union proves the assertion.
